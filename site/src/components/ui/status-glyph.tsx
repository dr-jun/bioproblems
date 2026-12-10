import * as React from "react";
import { cn } from "@/lib/utils";
import {
  THREE_BODY_FRAMES,
  THREE_BODY_LOOP_SEC,
  THREE_BODY_TRACK,
} from "./threebody-recording";

/**
 * Adapted from Solid Glass StatusGlyph (https://github.com/deeplethe/solid-glass, MIT).
 * Default `threebody` activity plays back a pre-recorded, exact Newtonian gravitational
 * Three-Body periodic choreography (Šuvakov–Dmitrašinović Moth II, PRL 2013) with
 * Catmull-Rom spline interpolation and subtle 3D depth parallax on a seamless loop.
 */
export type Activity = "threebody" | "thinking" | "searching" | "running" | "writing";
type Dot = { x: number; y: number; z: number; o: number; s: number };
type Figure = (t: number) => Dot[];

const TAU = Math.PI * 2;
const cycle = (t: number, period: number) => (((t % period) + period) % period) / period;
const easeInOut = (u: number) => (u < 0.5 ? 4 * u * u * u : 1 - Math.pow(-2 * u + 2, 3) / 2);
const lerp = (a: number, b: number, k: number) => a + (b - a) * k;

const CORNERS = [
  { x: 8, y: 2.6 },
  { x: 13, y: 11.4 },
  { x: 3, y: 11.4 },
];

const RADIUS = 1.68;

function catmullRom(p0: number, p1: number, p2: number, p3: number, u: number): number {
  const u2 = u * u;
  const u3 = u2 * u;
  return (
    0.5 *
    (2 * p1 +
      (-p0 + p2) * u +
      (2 * p0 - 5 * p1 + 4 * p2 - p3) * u2 +
      (-p0 + 3 * p1 - 3 * p2 + p3) * u3)
  );
}

/**
 * Seamless recorded playback of the Moth II Newtonian 3-body solution with gentle 3D
 * camera precession so the three bodies cross smoothly in front of and behind each other.
 */
const threebody: Figure = (t) => {
  const phase = cycle(t, THREE_BODY_LOOP_SEC);
  const f = phase * THREE_BODY_FRAMES;
  const i1 = Math.floor(f) % THREE_BODY_FRAMES;
  const i0 = (i1 - 1 + THREE_BODY_FRAMES) % THREE_BODY_FRAMES;
  const i2 = (i1 + 1) % THREE_BODY_FRAMES;
  const i3 = (i1 + 2) % THREE_BODY_FRAMES;
  const frac = f - Math.floor(f);

  const phi = TAU * phase;
  const tiltCos = Math.cos(0.42 * Math.sin(phi));
  const tiltSin = Math.sin(phi);
  const yCos = Math.cos(0.42);
  const ySin = Math.sin(0.42);

  const dots: Dot[] = [];
  for (let b = 0; b < 3; b++) {
    const ox = b * 2;
    const oy = ox + 1;
    const bx = catmullRom(
      THREE_BODY_TRACK[i0 * 6 + ox],
      THREE_BODY_TRACK[i1 * 6 + ox],
      THREE_BODY_TRACK[i2 * 6 + ox],
      THREE_BODY_TRACK[i3 * 6 + ox],
      frac
    );
    const by = catmullRom(
      THREE_BODY_TRACK[i0 * 6 + oy],
      THREE_BODY_TRACK[i1 * 6 + oy],
      THREE_BODY_TRACK[i2 * 6 + oy],
      THREE_BODY_TRACK[i3 * 6 + oy],
      frac
    );

    const rx = bx * tiltCos - by * 0.14 * tiltSin;
    const ry = by * yCos;
    const rz = by * ySin * Math.cos(phi) + bx * 0.34 * tiltSin;

    const persp = 4.4 / (4.4 - rz);
    const depth = Math.max(0, Math.min(1, (rz + 0.85) / 1.7));
    dots.push({
      x: 8 + rx * 4.7 * persp,
      y: 8 + ry * 4.7 * persp,
      z: rz,
      o: 0.54 + 0.46 * depth,
      s: 0.8 + 0.36 * depth,
    });
  }

  // Draw back-to-front so closer bodies naturally pass in front of farther ones
  dots.sort((a, b) => a.z - b.z);
  return dots;
};

const spin: Figure = (t) => {
  const u = cycle(t, 3.2);
  const turn = TAU * easeInOut(u) - TAU / 4;
  return [0, 1, 2].map((i) => {
    const angle = turn + (i * TAU) / 3;
    return {
      x: 8 + 4.7 * Math.cos(angle),
      y: 8.4 + 4.7 * Math.sin(angle),
      z: 0,
      o: 0.55 + 0.45 * (0.5 + 0.5 * Math.sin(TAU * (u - i / 3))),
      s: 1,
    };
  });
};

const reach: Figure = (t) =>
  [0, 1, 2].map((i) => {
    const p = cycle(t - i * 0.66, 2.2);
    const out = 1 - Math.pow(1 - p, 3);
    const far = { x: 8 + (CORNERS[i].x - 8) * 1.2, y: 8 + (CORNERS[i].y - 8) * 1.2 };
    return {
      x: lerp(8, far.x, out),
      y: lerp(8, far.y, out),
      z: 0,
      o: p < 0.18 ? p / 0.18 : 1 - (p - 0.18) / 0.82,
      s: 0.65 + 0.35 * out,
    };
  });

const wave: Figure = (t) =>
  [0, 1, 2].map((i) => {
    const phase = cycle(t - i * 0.16, 1.4);
    const lift = phase < 0.5 ? Math.sin(Math.PI * (phase / 0.5)) : 0;
    return { x: 3.5 + 4.5 * i, y: 9 - 2.8 * lift, z: 0, o: 0.45 + 0.55 * lift, s: 1 };
  });

const FIGURES: Record<Activity, Figure> = {
  threebody,
  thinking: threebody,
  running: spin,
  searching: reach,
  writing: wave,
};

export function StatusGlyph({
  activity = "threebody",
  staticPose = false,
  className,
}: {
  activity?: Activity;
  staticPose?: boolean;
  className?: string;
}) {
  const svg = React.useRef<SVGSVGElement>(null);

  React.useEffect(() => {
    const element = svg.current;
    if (!element) return;
    const circles = [...element.querySelectorAll("circle")];
    const reducedMotion = window.matchMedia("(prefers-reduced-motion: reduce)");
    const fig = FIGURES[activity];

    const draw = (dots: Dot[]) => {
      dots.forEach((dot, i) => {
        const circle = circles[i];
        if (!circle) return;
        circle.setAttribute("cx", dot.x.toFixed(2));
        circle.setAttribute("cy", dot.y.toFixed(2));
        circle.setAttribute("r", (RADIUS * dot.s).toFixed(2));
        circle.setAttribute("opacity", Math.max(0, Math.min(1, dot.o)).toFixed(2));
      });
    };

    if (staticPose || reducedMotion.matches) {
      draw(fig(0));
      return;
    }

    let frame: number | null = null;
    const began = performance.now();
    const step = (now: number) => {
      if (!document.hidden) {
        draw(fig((now - began) / 1000));
      }
      frame = requestAnimationFrame(step);
    };
    frame = requestAnimationFrame(step);
    return () => {
      if (frame !== null) cancelAnimationFrame(frame);
    };
  }, [activity, staticPose]);

  return (
    <svg
      ref={svg}
      data-slot="status-glyph"
      viewBox="0 0 16 16"
      aria-hidden="true"
      fill="currentColor"
      className={cn("size-4 shrink-0 overflow-visible", className)}
    >
      {CORNERS.map((corner, i) => (
        <circle key={i} cx={corner.x} cy={corner.y} r={RADIUS} />
      ))}
    </svg>
  );
}

export function RollingNumber({ value, className }: { value: number; className?: string }) {
  const [shown, setShown] = React.useState(value);
  const from = React.useRef(value);

  React.useEffect(() => {
    const start = from.current;
    if (start === value) return;
    if (window.matchMedia("(prefers-reduced-motion: reduce)").matches) {
      from.current = value;
      setShown(value);
      return;
    }
    const began = performance.now();
    let frame = requestAnimationFrame(function step(now) {
      const t = Math.min(1, (now - began) / 320);
      const next = Math.round(start + (value - start) * t);
      from.current = next;
      setShown(next);
      if (t < 1) frame = requestAnimationFrame(step);
    });
    return () => cancelAnimationFrame(frame);
  }, [value]);

  return <span className={cn("tabular-nums", className)}>{shown.toLocaleString()}</span>;
}
