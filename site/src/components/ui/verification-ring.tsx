import { useEffect, useRef, useState } from "react";
import type { CatalogPayload, Lang } from "@/types";
import { cn } from "@/lib/utils";

/**
 * Adapted from Solid Glass ContextRing (https://github.com/deeplethe/solid-glass, MIT).
 * Shows machine-verification coverage at a glance and opens a thick glass popover breakdown.
 */
export function VerificationRing({
  stats,
  lang,
}: {
  stats: CatalogPayload["stats"];
  lang: Lang;
}) {
  const [open, setOpen] = useState(false);
  const rootRef = useRef<HTMLDivElement>(null);

  useEffect(() => {
    if (!open) return;
    const onDocClick = (e: MouseEvent) => {
      if (rootRef.current && !rootRef.current.contains(e.target as Node)) {
        setOpen(false);
      }
    };
    const onKey = (e: KeyboardEvent) => {
      if (e.key === "Escape") setOpen(false);
    };
    document.addEventListener("mousedown", onDocClick);
    document.addEventListener("keydown", onKey);
    return () => {
      document.removeEventListener("mousedown", onDocClick);
      document.removeEventListener("keydown", onKey);
    };
  }, [open]);

  const total = Math.max(stats.total, 1);
  const l1 = stats.by_tier["L1-lean"] || 0;
  const l2 = stats.by_tier["L2-certified"] || 0;
  const l3 = stats.by_tier["L3-reduction"] || 0;
  const openCount = stats.by_tier.open || 0;
  const formalRatio = Math.min(l1 / total, 1);
  const pct = Math.round(formalRatio * 100);

  const r = 6;
  const around = 2 * Math.PI * r;

  const parts = [
    {
      key: "l1",
      label: lang === "ko" ? "L1 · Lean 4 형식증명" : "L1 · Lean 4 Formal",
      count: l1,
      color: "var(--tier-l1)",
    },
    {
      key: "l2",
      label: lang === "ko" ? "L2 · SymPy 계산인증" : "L2 · SymPy Certified",
      count: l2,
      color: "var(--tier-l2)",
    },
    {
      key: "l3",
      label: lang === "ko" ? "L3 · 구조 환원 트리" : "L3 · Reduction Tree",
      count: l3,
      color: "var(--tier-l3)",
    },
    {
      key: "open",
      label: lang === "ko" ? "미해결 연구 목표" : "Open Research Targets",
      count: openCount,
      color: "var(--muted-foreground)",
    },
  ];

  return (
    <div ref={rootRef} className="relative">
      <button
        type="button"
        data-slot="context-ring"
        aria-expanded={open}
        aria-label={
          lang === "ko"
            ? `검증 현황: L1 ${l1}/${stats.total} (${pct}%)`
            : `Verification coverage: L1 ${l1}/${stats.total} (${pct}%)`
        }
        onClick={() => setOpen((v) => !v)}
        className={cn(
          "glass-held inline-flex h-7 items-center gap-1.5 rounded-md px-2 text-[12px] text-foreground/90 transition-colors outline-none cursor-pointer hover:bg-accent focus-visible:bg-accent"
        )}
      >
        <svg viewBox="0 0 16 16" className="size-3.5 -rotate-90" style={{ color: "var(--tier-l1)" }}>
          <circle cx="8" cy="8" r={r} fill="none" stroke="currentColor" strokeOpacity="0.2" strokeWidth="2.1" />
          <circle
            cx="8"
            cy="8"
            r={r}
            fill="none"
            stroke="currentColor"
            strokeWidth="2.1"
            strokeLinecap="round"
            strokeDasharray={`${around * formalRatio} ${around}`}
            className="transition-[stroke-dasharray] duration-500"
          />
        </svg>
        <span className="font-mono text-[11.5px] tabular-nums">
          {l1.toLocaleString()}/{stats.total.toLocaleString()}
        </span>
        <span className="hidden text-[11px] text-muted-foreground sm:inline">L1</span>
      </button>

      {open && (
        <div
          role="dialog"
          aria-label={lang === "ko" ? "검증 현황 요약" : "Verification telemetry"}
          className="bg-popover text-popover-foreground animate-float-in absolute right-0 top-9 z-50 w-76 rounded-lg p-3.5"
        >
          <div className="mb-2 flex items-baseline justify-between text-[12.5px]">
            <span className="font-medium text-foreground">
              {lang === "ko" ? "기계 검증 현황" : "Verification Coverage"}
            </span>
            <span className="font-mono text-[12px] text-muted-foreground tabular-nums">
              {l1.toLocaleString()} / {stats.total.toLocaleString()} ({pct}%)
            </span>
          </div>

          <div className="mb-3 flex h-1.5 gap-0.5 overflow-hidden rounded-full bg-secondary">
            {parts.map((p) => (
              <div
                key={p.key}
                style={{
                  width: `${(p.count / total) * 100}%`,
                  backgroundColor: p.color,
                }}
                className="h-full transition-[width] duration-300"
              />
            ))}
          </div>

          <ul className="space-y-1.5 text-[12px]">
            {parts.map((p) => (
              <li key={p.key} className="flex items-center gap-2">
                <span
                  aria-hidden="true"
                  className="size-2 shrink-0 rounded-[2px]"
                  style={{ backgroundColor: p.color }}
                />
                <span className="mr-auto text-foreground/85">{p.label}</span>
                <span className="font-mono text-muted-foreground tabular-nums">
                  {p.count.toLocaleString()}
                </span>
                <span className="w-10 text-right font-mono text-[11px] text-muted-foreground tabular-nums">
                  {Math.round((p.count / total) * 100)}%
                </span>
              </li>
            ))}
          </ul>

          <p className="mt-3 border-t border-border/70 pt-2.5 text-[11px] leading-relaxed text-muted-foreground">
            {lang === "ko"
              ? "모든 L1 증명은 Lean 4.33.1 + Mathlib, sorry 0건, 표준 공리 3종, 비공허성 증명을 CI에서 통과했습니다."
              : "All L1 proofs compile in Lean 4.33.1 + Mathlib with 0 sorry, standard 3 axioms, and compiled non-vacuity witnesses."}
          </p>
        </div>
      )}
    </div>
  );
}
