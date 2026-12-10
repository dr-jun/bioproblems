import { useMemo, useState } from "react";
import type { CatalogPayload, Lang, ProblemStatus, ProvenanceKind, VerificationTier } from "../types";
import { provenanceLabel, statusLabel, tierLabel, UI_TEXT } from "../i18n";

interface HomeViewProps {
  catalog: CatalogPayload;
  lang: Lang;
  onSelectProblem: (id: string) => void;
}

export function HomeView({ catalog, lang, onSelectProblem }: HomeViewProps) {
  const t = UI_TEXT[lang];
  const [selectedDisc, setSelectedDisc] = useState<string>("all");
  const [selectedStatus, setSelectedStatus] = useState<string>("all");
  const [selectedTier, setSelectedTier] = useState<string>("all");
  const [selectedProv, setSelectedProv] = useState<string>("all");
  const [query, setQuery] = useState("");

  const discMap = useMemo(
    () => new Map(catalog.disciplines.map((d) => [d.id, d])),
    [catalog.disciplines]
  );

  const filtered = useMemo(() => {
    const q = query.trim().toLowerCase();
    return catalog.problems.filter((p) => {
      if (selectedDisc !== "all") {
        const hitsPrimary = p.discipline === selectedDisc;
        const hitsCross = (p.cross_disciplines || []).includes(selectedDisc);
        if (!hitsPrimary && !hitsCross) return false;
      }
      if (selectedStatus !== "all" && p.status !== selectedStatus) return false;
      if (selectedTier !== "all" && p.verification_tier !== selectedTier) return false;
      if (selectedProv !== "all" && (p.provenance?.kind || "original") !== selectedProv) return false;
      if (q) {
        const hay = [
          p.id,
          p.title,
          p.title_ko,
          p.biological_context,
          p.biological_context_ko,
          p.mathematical_statement,
          p.source.citation,
          p.source.arxiv || "",
          p.source.doi || "",
          p.discipline,
        ]
          .join(" ")
          .toLowerCase();
        if (!hay.includes(q)) return false;
      }
      return true;
    });
  }, [catalog.problems, selectedDisc, selectedStatus, selectedTier, selectedProv, query]);

  const activeDiscObj = selectedDisc !== "all" ? discMap.get(selectedDisc) : null;

  return (
    <>
      <section className="hero">
        <div className="container">
          <div className="hero-eyebrow">{t.heroEyebrow}</div>
          <h1>{catalog.site.tagline[lang]}</h1>
          <p className="hero-sub">{t.heroSub}</p>
          <div className="stats-row">
            <div className="stat-card">
              <div className="stat-value">{catalog.stats.total}</div>
              <div className="stat-label">{t.statTotal}</div>
            </div>
            <div className="stat-card">
              <div className="stat-value">{catalog.stats.by_tier["L1-lean"] || 0}</div>
              <div className="stat-label">{t.statL1}</div>
            </div>
            <div className="stat-card">
              <div className="stat-value">{catalog.stats.by_tier["L2-certified"] || 0}</div>
              <div className="stat-label">{t.statL2}</div>
            </div>
            <div className="stat-card">
              <div className="stat-value">{catalog.stats.by_status.partial || 0}</div>
              <div className="stat-label">{t.statPartial}</div>
            </div>
            <div className="stat-card">
              <div className="stat-value">{catalog.stats.by_status.open || 0}</div>
              <div className="stat-label">{t.statOpen}</div>
            </div>
          </div>
        </div>
      </section>

      <main className="container section">
        {/* Flat, completely equal 12 biomedical disciplines */}
        <div className="discipline-bar" role="tablist" aria-label="Biomedical disciplines">
          <button
            className={`disc-pill ${selectedDisc === "all" ? "active" : ""}`}
            onClick={() => setSelectedDisc("all")}
          >
            <span>{t.allDisciplines}</span>
            <span className="disc-count">{catalog.stats.total}</span>
          </button>
          {catalog.disciplines.map((d) => (
            <button
              key={d.id}
              className={`disc-pill ${selectedDisc === d.id ? "active" : ""}`}
              onClick={() => setSelectedDisc(d.id)}
              title={lang === "ko" ? d.summary_ko : d.summary_en}
            >
              <span className="disc-dot" style={{ background: d.accent }} />
              <span>{lang === "ko" ? d.ko : d.en}</span>
              <span className="disc-count">{catalog.stats.by_discipline[d.id] || 0}</span>
            </button>
          ))}
        </div>

        {activeDiscObj && (
          <div className="panel" style={{ padding: "14px 18px", marginBottom: "18px" }}>
            <strong style={{ marginRight: 8 }}>
              {lang === "ko" ? activeDiscObj.ko : activeDiscObj.en}
            </strong>
            <span style={{ color: "var(--ink-muted)", fontSize: "13.5px" }}>
              {lang === "ko" ? activeDiscObj.summary_ko : activeDiscObj.summary_en}
            </span>
          </div>
        )}

        <div className="controls-row">
          <input
            type="search"
            className="search-input"
            placeholder={t.searchPlaceholder}
            value={query}
            onChange={(e) => setQuery(e.target.value)}
          />
          <select
            className="select-input"
            value={selectedStatus}
            onChange={(e) => setSelectedStatus(e.target.value)}
            aria-label="Filter by status"
          >
            <option value="all">{t.filterStatusAll}</option>
            {(["verified", "partial", "open", "disproved"] as ProblemStatus[]).map((st) => (
              <option key={st} value={st}>
                {statusLabel(st, lang)}
              </option>
            ))}
          </select>
          <select
            className="select-input"
            value={selectedTier}
            onChange={(e) => setSelectedTier(e.target.value)}
            aria-label="Filter by verification tier"
          >
            <option value="all">{t.filterTierAll}</option>
            {(["L1-lean", "L2-certified", "L3-reduction", "open"] as VerificationTier[]).map((tier) => (
              <option key={tier} value={tier}>
                {tierLabel(tier, lang)}
              </option>
            ))}
          </select>
          <select
            className="select-input"
            value={selectedProv}
            onChange={(e) => setSelectedProv(e.target.value)}
            aria-label="Filter by provenance"
          >
            <option value="all">{lang === "ko" ? "모든 출처 유형" : "Any provenance"}</option>
            {(["original", "independent_verification", "seed_open"] as ProvenanceKind[]).map((pk) => (
              <option key={pk} value={pk}>
                {provenanceLabel(pk, lang)}
              </option>
            ))}
          </select>
        </div>

        {filtered.length === 0 ? (
          <div className="panel" style={{ textAlign: "center", padding: "40px 20px" }}>
            <p style={{ color: "var(--ink-muted)", marginBottom: 14 }}>{t.noMatches}</p>
            <button
              className="btn-secondary"
              onClick={() => {
                setSelectedDisc("all");
                setSelectedStatus("all");
                setSelectedTier("all");
                setSelectedProv("all");
                setQuery("");
              }}
            >
              {t.clearFilters}
            </button>
          </div>
        ) : (
          <div className="problem-list">
            {filtered.map((p) => {
              const disc = discMap.get(p.discipline);
              return (
                <article
                  key={p.id}
                  className="problem-card"
                  onClick={() => onSelectProblem(p.id)}
                  tabIndex={0}
                  onKeyDown={(e) => {
                    if (e.key === "Enter" || e.key === " ") {
                      e.preventDefault();
                      onSelectProblem(p.id);
                    }
                  }}
                >
                  <div className="card-meta-top">
                    <div className="badges-row">
                      <span className="badge badge-discipline">
                        <span
                          className="disc-dot"
                          style={{ background: disc?.accent || "#64748b" }}
                        />
                        {disc ? (lang === "ko" ? disc.ko : disc.en) : p.discipline}
                      </span>
                      <span className={`badge badge-tier-${p.verification_tier}`}>
                        {tierLabel(p.verification_tier, lang)}
                      </span>
                      {p.provenance && (
                        <span className={`badge badge-prov-${p.provenance.kind}`}>
                          {provenanceLabel(p.provenance.kind, lang)}
                        </span>
                      )}
                    </div>
                    <span className={`badge badge-status-${p.status}`}>
                      {statusLabel(p.status, lang)}
                    </span>
                  </div>

                  <h3>{lang === "ko" ? p.title_ko : p.title}</h3>
                  <p>{lang === "ko" ? p.biological_context_ko : p.biological_context}</p>

                  <div className="card-footer">
                    <span>
                      {p.source.arxiv
                        ? `arXiv:${p.source.arxiv}`
                        : p.source.doi
                          ? `DOI:${p.source.doi}`
                          : p.source.year}
                    </span>
                    <span>
                      {t.difficultyLabel} {p.difficulty}/100 · {p.reduction_tree.length}{" "}
                      {lang === "ko" ? "노드" : "nodes"}
                    </span>
                  </div>
                </article>
              );
            })}
          </div>
        )}
      </main>
    </>
  );
}
