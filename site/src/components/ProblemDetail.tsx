import { useEffect, useMemo, useState } from "react";
import type {
  Discipline,
  Lang,
  ProblemDetailRecord,
  SiteConfig,
} from "../types";
import { provenanceLabel, statusLabel, tierLabel, UI_TEXT } from "../i18n";
import { ReductionTree } from "./ReductionTree";
import { CitationModal } from "./CitationModal";

interface ProblemDetailProps {
  problemId: string;
  disciplines: Discipline[];
  site: SiteConfig;
  lang: Lang;
  onBack: () => void;
}

type CodeTabKey = "statement" | "proof" | "cert_script" | "cert_json";

export function ProblemDetail({
  problemId,
  disciplines,
  site,
  lang,
  onBack,
}: ProblemDetailProps) {
  const t = UI_TEXT[lang];
  const [detail, setDetail] = useState<ProblemDetailRecord | null>(null);
  const [error, setError] = useState<string | null>(null);
  const [activeTab, setActiveTab] = useState<CodeTabKey>("statement");
  const [showCite, setShowCite] = useState(false);

  const discMap = useMemo(
    () => new Map(disciplines.map((d) => [d.id, d])),
    [disciplines]
  );

  useEffect(() => {
    let cancelled = false;
    setDetail(null);
    setError(null);
    fetch(`/data/problems/${encodeURIComponent(problemId)}.json`)
      .then((res) => {
        if (!res.ok) throw new Error(`HTTP ${res.status}`);
        return res.json() as Promise<ProblemDetailRecord>;
      })
      .then((data) => {
        if (cancelled) return;
        setDetail(data);
        const emb = data.embedded_artifacts;
        if (emb.lean_proof_codes.length > 0) setActiveTab("proof");
        else if (emb.lean_statement_code) setActiveTab("statement");
        else if (emb.certificate_code) setActiveTab("cert_script");
        else if (emb.certificate_payload) setActiveTab("cert_json");
      })
      .catch((err) => {
        if (!cancelled) setError(String(err));
      });
    return () => {
      cancelled = true;
    };
  }, [problemId]);

  if (error) {
    return (
      <main className="container section">
        <button className="back-btn" onClick={onBack}>
          ← {t.backToCatalog}
        </button>
        <div className="panel">
          <p>Could not load problem `{problemId}` ({error}).</p>
        </div>
      </main>
    );
  }

  if (!detail) {
    return (
      <main className="container section">
        <div className="panel">Loading {problemId}...</div>
      </main>
    );
  }

  const disc = discMap.get(detail.discipline);
  const emb = detail.embedded_artifacts;
  const hasAnyCode =
    Boolean(emb.lean_statement_code) ||
    emb.lean_proof_codes.length > 0 ||
    Boolean(emb.certificate_code) ||
    Boolean(emb.certificate_payload);

  const activeCode = (() => {
    if (activeTab === "statement") return emb.lean_statement_code || "";
    if (activeTab === "proof") return emb.lean_proof_codes[0]?.code || "";
    if (activeTab === "cert_script") return emb.certificate_code || "";
    if (activeTab === "cert_json")
      return emb.certificate_payload
        ? JSON.stringify(emb.certificate_payload, null, 2)
        : "";
    return "";
  })();

  const handleInspectArtifact = (path: string) => {
    if (path.includes("Proofs/")) setActiveTab("proof");
    else if (path.includes("Statements/")) setActiveTab("statement");
    else if (path.endsWith(".py")) setActiveTab("cert_script");
    else if (path.endsWith(".json")) setActiveTab("cert_json");
    const el = document.getElementById("artifacts-inspector");
    el?.scrollIntoView({ behavior: "smooth" });
  };

  return (
    <>
      <section className="detail-header">
        <div className="container">
          <button className="back-btn" onClick={onBack}>
            ← {t.backToCatalog}
          </button>

          <div className="badges-row">
            <span className="badge badge-discipline">
              <span
                className="disc-dot"
                style={{ background: disc?.accent || "#64748b" }}
              />
              {disc ? (lang === "ko" ? disc.ko : disc.en) : detail.discipline}
            </span>
            <span className={`badge badge-tier-${detail.verification_tier}`}>
              {tierLabel(detail.verification_tier, lang)}
            </span>
            <span className={`badge badge-status-${detail.status}`}>
              {statusLabel(detail.status, lang)}
            </span>
            {detail.provenance && (
              <span className={`badge badge-prov-${detail.provenance.kind}`}>
                {provenanceLabel(detail.provenance.kind, lang)}
              </span>
            )}
            <span className="badge badge-discipline">
              {t.difficultyLabel} {detail.difficulty}/100
            </span>
          </div>

          <h1>{lang === "ko" ? detail.title_ko : detail.title}</h1>
          <div style={{ color: "var(--ink-faint)", fontSize: 13.5, fontFamily: "var(--font-mono)" }}>
            id: {detail.id} · {t.updatedLabel}: {detail.updated_at}
            {detail.cross_disciplines && detail.cross_disciplines.length > 0 && (
              <>
                {" · "}
                {t.crossTagPrefix}{" "}
                {detail.cross_disciplines
                  .map((cd) => {
                    const obj = discMap.get(cd);
                    return obj ? (lang === "ko" ? obj.ko : obj.en) : cd;
                  })
                  .join(", ")}
              </>
            )}
          </div>

          <div className="detail-actions">
            <button className="btn-primary" onClick={() => setShowCite(true)}>
              {t.citeBtn}
            </button>
            <a
              className="btn-secondary"
              href={detail.source.url}
              target="_blank"
              rel="noreferrer"
            >
              {lang === "ko" ? "원 논문 보기 ↗" : "Read Primary Paper ↗"}
            </a>
            <a
              className="btn-secondary"
              href={`${site.repoUrl}/compare`}
              target="_blank"
              rel="noreferrer"
            >
              {t.contributePrBtn} ↗
            </a>
          </div>
        </div>
      </section>

      <main className="container section">
        <div className="workbench-grid">
          <div className="panel" style={{ marginBottom: 0 }}>
            <h2>{t.bioContextTitle}</h2>
            <p style={{ margin: 0 }}>
              {lang === "ko" ? detail.biological_context_ko : detail.biological_context}
            </p>
            <div className="nonvacuity-box">
              <strong>✓</strong>
              <div>
                <strong>{t.nonVacuityTitle}</strong> —{" "}
                {detail.non_vacuity.checked ? t.nonVacuityPass : "Pending"}.{" "}
                {detail.non_vacuity.witness_summary}
              </div>
            </div>
          </div>

          <div className="panel" style={{ marginBottom: 0 }}>
            <h2>{t.mathTitle}</h2>
            <p style={{ margin: 0 }}>{detail.mathematical_statement}</p>
            {detail.equations && detail.equations.length > 0 && (
              <div className="equation-box">
                {detail.equations.map((eq, idx) => (
                  <div key={idx}>{eq}</div>
                ))}
              </div>
            )}
            <div className="open-callout">
              <strong>{t.openTargetLabel}:</strong>{" "}
              {lang === "ko" ? detail.open_question_ko : detail.open_question}
            </div>
          </div>
        </div>

        <div className="panel">
          <h2>{t.reductionTreeTitle}</h2>
          <ReductionTree
            nodes={detail.reduction_tree}
            lang={lang}
            onInspectArtifact={hasAnyCode ? handleInspectArtifact : undefined}
          />
        </div>

        {hasAnyCode && (
          <div className="panel" id="artifacts-inspector">
            <h2>{t.artifactsTitle}</h2>
            <div className="code-tabs">
              {emb.lean_statement_code && (
                <button
                  className={`code-tab ${activeTab === "statement" ? "active" : ""}`}
                  onClick={() => setActiveTab("statement")}
                >
                  {t.tabStatement}
                </button>
              )}
              {emb.lean_proof_codes.length > 0 && (
                <button
                  className={`code-tab ${activeTab === "proof" ? "active" : ""}`}
                  onClick={() => setActiveTab("proof")}
                >
                  {t.tabProof}
                </button>
              )}
              {emb.certificate_code && (
                <button
                  className={`code-tab ${activeTab === "cert_script" ? "active" : ""}`}
                  onClick={() => setActiveTab("cert_script")}
                >
                  {t.tabCertScript}
                </button>
              )}
              {emb.certificate_payload && (
                <button
                  className={`code-tab ${activeTab === "cert_json" ? "active" : ""}`}
                  onClick={() => setActiveTab("cert_json")}
                >
                  {t.tabCertJson}
                </button>
              )}
            </div>
            <pre className="code-block">{activeCode}</pre>
          </div>
        )}

        <div className="workbench-grid">
          <div className="panel" style={{ marginBottom: 0 }}>
            <h2>{t.sourceTitle}</h2>
            <p style={{ margin: "0 0 8px", fontWeight: 500 }}>{detail.source.citation}</p>
            <div style={{ fontSize: 13, color: "var(--ink-muted)", fontFamily: "var(--font-mono)" }}>
              Target: {detail.source.target_ref}
              <br />
              Link:{" "}
              <a href={detail.source.url} target="_blank" rel="noreferrer">
                {detail.source.url}
              </a>
              {detail.provenance?.upstream_url && (
                <>
                  <br />
                  Seed ({detail.provenance.upstream_source || "upstream"}):{" "}
                  <a href={detail.provenance.upstream_url} target="_blank" rel="noreferrer">
                    {detail.provenance.upstream_id || detail.provenance.upstream_url}
                  </a>
                </>
              )}
              {detail.provenance?.note && (
                <>
                  <br />
                  Note: {detail.provenance.note}
                </>
              )}
            </div>
          </div>

          <div className="panel" style={{ marginBottom: 0 }}>
            <h2>{t.contributorsTitle}</h2>
            <div className="badges-row">
              {detail.contributors.map((c, idx) => (
                <span key={idx} className="badge badge-discipline">
                  @{c.handle} · {c.role}
                </span>
              ))}
            </div>
          </div>
        </div>
      </main>

      {showCite && (
        <CitationModal
          problem={detail}
          site={site}
          lang={lang}
          onClose={() => setShowCite(false)}
        />
      )}
    </>
  );
}
