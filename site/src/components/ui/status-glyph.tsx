import * as React from "react";
import { cn } from "@/lib/utils";

/**
 * Adapted from Solid Glass (https://github.com/deeplethe/solid-glass, MIT).
 * Three points of light in subtle orbital/triadic motion.
 */
export type Activity = "thinking" | "searching" | "running" | "writing";
type Dot = { x: number; y: number; o: number; s: number };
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

const EYE = 18;
function seen(x: number, y: number, z: number): Dot {
  const scale = EYE / (EYE - z);
  return {
    x: 8 + x * scale,
    y: 8 + y * scale,
    o: 0.56 + 0.44 * ((z + 5.8) / 11.6),
    s: 0.8 + 0.42 * ((z + 5.8) / 11.6),
  };
}
function tilted(x: number, y: number, z: number, aboutX: number, aboutZ: number) {
  const y1 = y * Math.cos(aboutX) - z * Math.sin(aboutX);
  const z1 = y * Math.sin(aboutX) + z * Math.cos(aboutX);
  return [
    x * Math.cos(aboutZ) - y1 * Math.sin(aboutZ),
    x * Math.sin(aboutZ) + y1 * Math.cos(aboutZ),
    z1,
  ] as const;
}

const atom: Figure = (t) =>
  [0, 1, 2].map((i) => {
    const angle = TAU * (t / 3.0) + i * 2.1;
    return seen(...tilted(5.8 * Math.cos(angle), 5.8 * Math.sin(angle), 0, 1.05, (i * TAU) / 6));
  });

const spin: Figure = (t) => {
  const u = cycle(t, 3.2);
  const turn = TAU * easeInOut(u) - TAU / 4;
  return [0, 1, 2].map((i) => {
    const angle = turn + (i * TAU) / 3;
    return {
      x: 8 + 4.7 * Math.cos(angle),
      y: 8.4 + 4.7 * Math.sin(angle),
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
      o: p < 0.18 ? p / 0.18 : 1 - (p - 0.18) / 0.82,
      s: 0.65 + 0.35 * out,
    };
  });

const wave: Figure = (t) =>
  [0, 1, 2].map((i) => {
    const phase = cycle(t - i * 0.16, 1.4);
    const lift = phase < 0.5 ? Math.sin(Math.PI * (phase / 0.5)) : 0;
    return { x: 3.5 + 4.5 * i, y: 9 - 2.8 * lift, o: 0.45 + 0.55 * lift, s: 1 };
  });

const FIGURES: Record<Activity, Figure> = {
  thinking: atom,
  running: spin,
  searching: reach,
  writing: wave,
};

const RADIUS = 2.15;

export function StatusGlyph({
  activity = "thinking",
  staticPose = false,
  showBonds = false,
  className,
}: {
  activity?: Activity;
  staticPose?: boolean;
  showBonds?: boolean;
  className?: string;
}) {
  const svg = React.useRef<SVGSVGElement>(null);

  React.useEffect(() => {
    const element = svg.current;
    if (!element) return;
    const circles = [...element.querySelectorAll("circle")];
    const polygon = element.querySelector("polygon");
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
      if (polygon && dots.length === 3) {
        polygon.setAttribute(
          "points",
          dots.map((d) => `${d.x.toFixed(2)},${d.y.toFixed(2)}`).join(" ")
        );
      }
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
  }, [activity, staticPose, showBonds]);

  return (
    <svg
      ref={svg}
      data-slot="status-glyph"
      viewBox="0 0 16 16"
      aria-hidden="true"
      fill="currentColor"
      className={cn("size-4 shrink-0 overflow-visible", className)}
    >
      {showBonds && (
        <polygon
          points="8,2.6 13,11.4 3,11.4"
          fill="none"
          stroke="currentColor"
          strokeWidth="0.65"
          strokeOpacity="0.28"
          strokeLinejoin="round"
        />
      )}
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
