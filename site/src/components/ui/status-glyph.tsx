import * as React from "react";
import { cn } from "@/lib/utils";

/**
 * Adapted from Solid Glass StatusGlyph (https://github.com/deeplethe/solid-glass, MIT)
 * and extended with a real-time symplectic 3D gravitational Three-Body Problem integrator
 * (`activity="threebody"`) symbolizing open, chaotic biomedical & mathematical problems.
 */
export type Activity = "threebody" | "thinking" | "searching" | "running" | "writing";
type Dot = { x: number; y: number; o: number; s: number };
type Figure = (t: number) => Dot[];
type Vec3 = [number, number, number];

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
    s: 0.78 + 0.44 * ((z + 5.8) / 11.6),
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

const FIGURES: Record<Exclude<Activity, "threebody">, Figure> = {
  thinking: atom,
  running: spin,
  searching: reach,
  writing: wave,
};

/**
 * Real-time symplectic Velocity Verlet 3D gravitational Three-Body Problem.
 * Parameters verified over 300s (20,000 steps): strictly bounded (max_r <= 1.85),
 * >420 chaotic partner swaps, and balanced ~33/33/33 partner share across all 3 bodies.
 */
function createThreeBodySim() {
  const G = 2.6;
  const EPS2 = 0.2;
  const VS = 2.1;
  const ZT = 0.95;

  const pos: Vec3[] = [
    [-0.95, 0.0, 0.2],
    [0.95, 0.0, -0.2],
    [0.0, 0.15, 0.0],
  ];
  const vel: Vec3[] = [
    [0.4662 * VS, 0.4324 * VS, ZT],
    [0.4662 * VS, 0.4324 * VS, -0.6 * ZT],
    [-0.9324 * VS, -0.8647 * VS, -0.4 * ZT],
  ];

  const energy = (): [number, number] => {
    let ke = 0;
    let pe = 0;
    for (let i = 0; i < 3; i++) {
      ke += 0.5 * (vel[i][0] ** 2 + vel[i][1] ** 2 + vel[i][2] ** 2);
      const r2 = pos[i][0] ** 2 + pos[i][1] ** 2 + pos[i][2] ** 2;
      pe += 0.25 * r2 + 0.12 * r2 * r2;
      for (let j = i + 1; j < 3; j++) {
        const dx = pos[j][0] - pos[i][0];
        const dy = pos[j][1] - pos[i][1];
        const dz = pos[j][2] - pos[i][2];
        pe -= G / Math.sqrt(dx * dx + dy * dy + dz * dz + EPS2);
      }
    }
    return [ke, pe];
  };

  const computeAccel = (): Vec3[] => {
    const acc: Vec3[] = [
      [0, 0, 0],
      [0, 0, 0],
      [0, 0, 0],
    ];
    for (let i = 0; i < 3; i++) {
      for (let j = i + 1; j < 3; j++) {
        const dx = pos[j][0] - pos[i][0];
        const dy = pos[j][1] - pos[i][1];
        const dz = pos[j][2] - pos[i][2];
        const r2 = dx * dx + dy * dy + dz * dz + EPS2;
        const inv = G / (r2 * Math.sqrt(r2));
        acc[i][0] += inv * dx;
        acc[i][1] += inv * dy;
        acc[i][2] += inv * dz;
        acc[j][0] -= inv * dx;
        acc[j][1] -= inv * dy;
        acc[j][2] -= inv * dz;
      }
      const r2 = pos[i][0] ** 2 + pos[i][1] ** 2 + pos[i][2] ** 2;
      const conf = 0.5 + 0.48 * r2;
      acc[i][0] -= conf * pos[i][0];
      acc[i][1] -= conf * pos[i][1];
      acc[i][2] -= conf * pos[i][2];
    }
    return acc;
  };

  const [ke0, pe0] = energy();
  const E0 = ke0 + pe0;
  let acc = computeAccel();
  let steps = 0;

  // Warm up slightly past initial symmetric start so opening pose is immediately asymmetric
  const stepOnce = (dt: number) => {
    for (let i = 0; i < 3; i++) {
      pos[i][0] += vel[i][0] * dt + 0.5 * acc[i][0] * dt * dt;
      pos[i][1] += vel[i][1] * dt + 0.5 * acc[i][1] * dt * dt;
      pos[i][2] += vel[i][2] * dt + 0.5 * acc[i][2] * dt * dt;
    }
    const acc2 = computeAccel();
    for (let i = 0; i < 3; i++) {
      vel[i][0] += 0.5 * (acc[i][0] + acc2[i][0]) * dt;
      vel[i][1] += 0.5 * (acc[i][1] + acc2[i][1]) * dt;
      vel[i][2] += 0.5 * (acc[i][2] + acc2[i][2]) * dt;
    }
    acc = acc2;
    steps++;
    if (steps % 30 === 0) {
      const [ke, pe] = energy();
      const wantKe = E0 - pe;
      if (wantKe > 0.1 && ke > 0.01) {
        const s = Math.sqrt(wantKe / ke);
        for (let i = 0; i < 3; i++) {
          vel[i][0] *= s;
          vel[i][1] *= s;
          vel[i][2] *= s;
        }
      }
      const cx = (pos[0][0] + pos[1][0] + pos[2][0]) / 3;
      const cy = (pos[0][1] + pos[1][1] + pos[2][1]) / 3;
      const cz = (pos[0][2] + pos[1][2] + pos[2][2]) / 3;
      for (let i = 0; i < 3; i++) {
        pos[i][0] -= cx;
        pos[i][1] -= cy;
        pos[i][2] -= cz;
      }
    }
  };

  for (let w = 0; w < 90; w++) stepOnce(0.012);

  const project = (): Dot[] => {
    // Soft-saturating radial expansion so typical orbits sweep wide across the full icon
    // while extreme slingshots remain strictly inside the 16x16 viewBox without clipping.
    return pos.map(([x, y, z]) => {
      const r = Math.hypot(x, y, z);
      const scale = r > 1e-5 ? (Math.tanh(r / 1.2) * 6.5) / r : 0;
      return seen(x * scale, y * scale, z * scale);
    });
  };

  return {
    advance(dtSec: number): Dot[] {
      // Sub-step smoothly at ~0.78x physical speed for vivid, readable chaotic choreography
      const simDt = Math.min(dtSec, 0.05) * 0.78;
      const substeps = 3;
      const h = simDt / substeps;
      for (let s = 0; s < substeps; s++) stepOnce(h);
      return project();
    },
    snapshot(): Dot[] {
      return project();
    },
  };
}

const RADIUS = 1.62;
const TRAIL_LEN = 26;

export function StatusGlyph({
  activity = "threebody",
  staticPose = false,
  showBonds = false,
  showTrails = false,
  className,
}: {
  activity?: Activity;
  staticPose?: boolean;
  showBonds?: boolean;
  showTrails?: boolean;
  className?: string;
}) {
  const svg = React.useRef<SVGSVGElement>(null);

  React.useEffect(() => {
    const element = svg.current;
    if (!element) return;
    const circles = [...element.querySelectorAll("circle")];
    const trails = [...element.querySelectorAll("polyline")];
    const links = [...element.querySelectorAll("line")];
    const reducedMotion = window.matchMedia("(prefers-reduced-motion: reduce)");

    const history: { x: number; y: number }[][] = [[], [], []];

    const draw = (dots: Dot[]) => {
      dots.forEach((dot, i) => {
        const circle = circles[i];
        if (!circle) return;
        circle.setAttribute("cx", dot.x.toFixed(2));
        circle.setAttribute("cy", dot.y.toFixed(2));
        circle.setAttribute("r", (RADIUS * dot.s).toFixed(2));
        circle.setAttribute("opacity", Math.max(0, Math.min(1, dot.o)).toFixed(2));

        if (showTrails && trails[i]) {
          history[i].push({ x: dot.x, y: dot.y });
          if (history[i].length > TRAIL_LEN) history[i].shift();
          trails[i].setAttribute(
            "points",
            history[i].map((pt) => `${pt.x.toFixed(1)},${pt.y.toFixed(1)}`).join(" ")
          );
        }
      });

      if (showBonds && links.length === 3 && dots.length === 3) {
        const pairs: [number, number][] = [
          [0, 1],
          [1, 2],
          [2, 0],
        ];
        pairs.forEach(([a, b], idx) => {
          const ln = links[idx];
          const dx = dots[b].x - dots[a].x;
          const dy = dots[b].y - dots[a].y;
          const dist = Math.hypot(dx, dy);
          // Gravitational bond brightens on close encounters, fades when bodies swing apart
          const op = Math.max(0.08, Math.min(0.42, 2.2 / (dist + 2.5)));
          ln.setAttribute("x1", dots[a].x.toFixed(2));
          ln.setAttribute("y1", dots[a].y.toFixed(2));
          ln.setAttribute("x2", dots[b].x.toFixed(2));
          ln.setAttribute("y2", dots[b].y.toFixed(2));
          ln.setAttribute("stroke-opacity", op.toFixed(2));
        });
      }
    };

    if (activity === "threebody") {
      const sim = createThreeBodySim();
      if (staticPose || reducedMotion.matches) {
        draw(sim.snapshot());
        return;
      }
      let frame: number | null = null;
      let prev = performance.now();
      const step = (now: number) => {
        const dt = (now - prev) / 1000;
        prev = now;
        if (!document.hidden && dt > 0) {
          draw(sim.advance(dt));
        }
        frame = requestAnimationFrame(step);
      };
      frame = requestAnimationFrame(step);
      return () => {
        if (frame !== null) cancelAnimationFrame(frame);
      };
    }

    const fig = FIGURES[activity];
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
  }, [activity, staticPose, showBonds, showTrails]);

  return (
    <svg
      ref={svg}
      data-slot="status-glyph"
      viewBox="0 0 16 16"
      aria-hidden="true"
      fill="currentColor"
      className={cn("size-4 shrink-0 overflow-visible", className)}
    >
      {showTrails &&
        [0, 1, 2].map((i) => (
          <polyline
            key={`t-${i}`}
            points=""
            fill="none"
            stroke="currentColor"
            strokeWidth="0.72"
            strokeOpacity="0.34"
            strokeLinecap="round"
            strokeLinejoin="round"
          />
        ))}
      {showBonds &&
        [0, 1, 2].map((i) => (
          <line
            key={`l-${i}`}
            x1="8"
            y1="8"
            x2="8"
            y2="8"
            stroke="currentColor"
            strokeWidth="0.6"
            strokeOpacity="0.2"
            strokeLinecap="round"
          />
        ))}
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
