import { useMemo } from "react";
import { ArrowUpRight, CheckCircle2, Layers, ShieldCheck, Sparkles } from "lucide-react";
import type { CatalogPayload, Lang } from "@/types";
import { tierDescription, tierLabel, UI_TEXT } from "@/i18n";
import { DisciplineIcon } from "./ui/tier-pill";
import { RollingNumber } from "./ui/status-glyph";

export function AtlasView({
  catalog,
  lang,
  onSelectDiscipline,
}: {
  catalog: CatalogPayload;
  lang: Lang;
  onSelectDiscipline: (discId: string) => void;
}) {
  const t = UI_TEXT[lang];

  const provenanceCounts = useMemo(() => {
    const bp = catalog.stats.by_provenance;
    if (bp) {
      return {
        original: bp.original || 0,
        independent: bp.independent_verification || 0,
        seed: bp.seed_open || 0,
      };
    }
    return { original: 0, independent: 0, seed: catalog.stats.by_tier.open || 0 };
  }, [catalog.stats]);

  const disciplineRows = useMemo(() => {
    const matMap = new Map((catalog.stats.discipline_matrix || []).map((m) => [m.id, m]));
    return catalog.disciplines.map((d) => {
      const m = matMap.get(d.id);
      return {
        d,
        total: m?.total ?? catalog.stats.by_discipline[d.id] ?? 0,
        crossCount: m?.cross_count ?? 0,
        l1: m?.l1 ?? 0,
        l2: m?.l2 ?? 0,
        l3: m?.l3 ?? 0,
        open: m?.open ?? 0,
        avgDiff: m?.avg_difficulty ?? 0,
      };
    });
  }, [catalog]);

  const l1Count = catalog.stats.by_tier["L1-lean"] || 0;
  const l1Pct = Math.round((l1Count / Math.max(catalog.stats.total, 1)) * 100);

  return (
    <main className="mx-auto max-w-[1400px] px-4 py-6 sm:px-6">
      <div className="mb-6 flex flex-wrap items-end justify-between gap-4">
        <div className="max-w-3xl">
          <div className="mb-1.5 inline-flex items-center gap-2 font-mono text-[11px] tracking-wider text-muted-foreground uppercase">
            <span className="size-1.5 rounded-full" style={{ backgroundColor: "var(--brand)" }} />
            {lang === "ko" ? "12개 동등 의생명 분과 매트릭스" : "Flat Equal-12 Biomedical Landscape"}
          </div>
          <h1 className="text-2xl font-semibold tracking-tight text-foreground sm:text-3xl">
            {t.atlasTitle}
          </h1>
          <p className="mt-1.5 text-[14px] leading-relaxed text-muted-foreground">
            {t.atlasLead}
          </p>
        </div>
      </div>

      {/* Telemetry summary strip */}
      <div className="mb-6 grid grid-cols-2 gap-3 lg:grid-cols-4">
        <div className="bg-card rounded-xl p-4">
          <div className="flex items-center justify-between text-[12px] text-muted-foreground">
            <span>{t.statTotal}</span>
            <Layers className="size-3.5" />
          </div>
          <div className="mt-2 flex items-baseline gap-2">
            <span className="text-2xl font-semibold tracking-tight text-foreground">
              <RollingNumber value={catalog.stats.total} />
            </span>
            <span className="font-mono text-[11.5px] text-muted-foreground">
              / 12 {lang === "ko" ? "분과" : "fields"}
            </span>
          </div>
        </div>

        <div className="bg-card rounded-xl p-4">
          <div className="flex items-center justify-between text-[12px] text-muted-foreground">
            <span>{t.statL1}</span>
            <ShieldCheck className="size-3.5" style={{ color: "var(--tier-l1)" }} />
          </div>
          <div className="mt-2 flex items-baseline gap-2">
            <span className="text-2xl font-semibold tracking-tight text-foreground">
              <RollingNumber value={l1Count} />
            </span>
            <span className="font-mono text-[11.5px]" style={{ color: "var(--tier-l1)" }}>
              {l1Pct}% {lang === "ko" ? "형식검증" : "formalized"}
            </span>
          </div>
        </div>

        <div className="bg-card rounded-xl p-4">
          <div className="flex items-center justify-between text-[12px] text-muted-foreground">
            <span>{lang === "ko" ? "출처 투명성" : "Provenance Split"}</span>
            <CheckCircle2 className="size-3.5 text-muted-foreground" />
          </div>
          <div className="mt-2 flex items-baseline gap-3 font-mono text-[13px] tabular-nums">
            <span className="text-foreground">
              <strong>{provenanceCounts.original}</strong>{" "}
              <span className="text-[11px] text-muted-foreground">
                {lang === "ko" ? "독자" : "orig"}
              </span>
            </span>
            <span className="text-foreground">
              <strong>{provenanceCounts.independent}</strong>{" "}
              <span className="text-[11px] text-muted-foreground">
                {lang === "ko" ? "클린룸" : "clean-room"}
              </span>
            </span>
            <span className="text-foreground">
              <strong>{provenanceCounts.seed.toLocaleString()}</strong>{" "}
              <span className="text-[11px] text-muted-foreground">
                {lang === "ko" ? "시드" : "open"}
              </span>
            </span>
          </div>
        </div>

        <div className="bg-card rounded-xl p-4">
          <div className="flex items-center justify-between text-[12px] text-muted-foreground">
            <span>{lang === "ko" ? "활성 연구 병목" : "Active Research Frontier"}</span>
            <Sparkles className="size-3.5" style={{ color: "var(--tier-l3)" }} />
          </div>
          <div className="mt-2 flex items-baseline gap-3 font-mono text-[13px] tabular-nums">
            <span className="text-foreground">
              <strong>{catalog.stats.by_status.partial || 0}</strong>{" "}
              <span className="text-[11px] text-muted-foreground">
                {lang === "ko" ? "부분진전" : "partial"}
              </span>
            </span>
            <span className="text-foreground">
              <strong>{(catalog.stats.by_status.open || 0).toLocaleString()}</strong>{" "}
              <span className="text-[11px] text-muted-foreground">
                {lang === "ko" ? "미해결" : "open"}
              </span>
            </span>
          </div>
        </div>
      </div>

      {/* Equal 12-discipline flat grid */}
      <div className="grid grid-cols-1 gap-3.5 sm:grid-cols-2 lg:grid-cols-3">
        {disciplineRows.map(({ d, total, crossCount, l1, l2, l3, open, avgDiff }) => {
          const denom = Math.max(total, 1);
          return (
            <button
              key={d.id}
              type="button"
              onClick={() => onSelectDiscipline(d.id)}
              className="bg-card group flex flex-col rounded-xl p-4 text-left transition-transform duration-150 outline-none cursor-pointer hover:-translate-y-0.5 focus-visible:ring-[3px] focus-visible:ring-ring/50"
            >
              <div className="flex items-center justify-between gap-2">
                <div className="flex items-center gap-2.5">
                  <span
                    className="glass-control flex size-8 items-center justify-center rounded-lg"
                    style={{ color: d.accent }}
                  >
                    <DisciplineIcon id={d.id} className="size-4" />
                  </span>
                  <div>
                    <div className="text-[14.5px] font-semibold text-foreground">
                      {lang === "ko" ? d.ko : d.en}
                    </div>
                    <div className="font-mono text-[11px] text-muted-foreground">
                      {lang === "ko" ? d.en : d.ko}
                    </div>
                  </div>
                </div>
                <div className="flex items-center gap-1.5">
                  <span className="font-mono text-lg font-semibold text-foreground tabular-nums">
                    {total.toLocaleString()}
                  </span>
                  <ArrowUpRight className="size-4 text-muted-foreground transition-transform group-hover:translate-x-0.5 group-hover:-translate-y-0.5 group-hover:text-foreground" />
                </div>
              </div>

              <p className="mt-3 line-clamp-2 min-h-[2.6rem] text-[12.5px] leading-relaxed text-muted-foreground">
                {lang === "ko" ? d.summary_ko : d.summary_en}
              </p>

              {/* Segmented verification glass bar */}
              <div className="mt-4">
                <div className="mb-1.5 flex items-center justify-between font-mono text-[11px] text-muted-foreground">
                  <span>
                    {lang === "ko"
                      ? `형식증명 ${l1} · 수치검증 ${l2} · 문제분해 ${l3} · 미해결 ${open.toLocaleString()}`
                      : `Lean 4 ${l1} · SymPy ${l2} · Decomposed ${l3} · Open ${open.toLocaleString()}`}
                  </span>
                  <span className="tabular-nums">
                    {Math.round((l1 / denom) * 100)}% {lang === "ko" ? "증명" : "proved"}
                  </span>
                </div>
                <div className="flex h-1.5 gap-0.5 overflow-hidden rounded-full bg-secondary">
                  {l1 > 0 && (
                    <div
                      title={`${tierLabel("L1-lean", lang)}: ${l1} — ${tierDescription("L1-lean", lang)}`}
                      style={{ width: `${(l1 / denom) * 100}%`, backgroundColor: "var(--tier-l1)" }}
                      className="h-full"
                    />
                  )}
                  {l2 > 0 && (
                    <div
                      title={`${tierLabel("L2-certified", lang)}: ${l2} — ${tierDescription("L2-certified", lang)}`}
                      style={{ width: `${(l2 / denom) * 100}%`, backgroundColor: "var(--tier-l2)" }}
                      className="h-full"
                    />
                  )}
                  {l3 > 0 && (
                    <div
                      title={`${tierLabel("L3-reduction", lang)}: ${l3} — ${tierDescription("L3-reduction", lang)}`}
                      style={{ width: `${(l3 / denom) * 100}%`, backgroundColor: "var(--tier-l3)" }}
                      className="h-full"
                    />
                  )}
                  {open > 0 && (
                    <div
                      title={`${tierLabel("open", lang)}: ${open.toLocaleString()} — ${tierDescription("open", lang)}`}
                      style={{ width: `${(open / denom) * 100}%`, backgroundColor: "var(--border)" }}
                      className="h-full"
                    />
                  )}
                </div>
              </div>

              <div className="mt-3 flex items-center justify-between border-t border-border/60 pt-2.5 font-mono text-[11px] text-muted-foreground">
                <span>
                  {lang === "ko" ? "평균 난이도" : "Avg diff"} {avgDiff}/100
                </span>
                <span>
                  +{crossCount} {lang === "ko" ? "연관 난제" : "cross-linked"}
                </span>
              </div>
            </button>
          );
        })}
      </div>
    </main>
  );
}
