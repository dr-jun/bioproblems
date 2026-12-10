import type { Lang, SiteConfig } from "../types";
import { UI_TEXT } from "../i18n";

interface ContributeViewProps {
  site: SiteConfig;
  lang: Lang;
}

export function ContributeView({ site, lang }: ContributeViewProps) {
  const t = UI_TEXT[lang];
  const localChecks = `python3 scripts/validate_catalog.py
python3 scripts/verify_certificates.py
python3 scripts/verify_lean.py
python3 scripts/build_site_data.py`;

  return (
    <main className="container section">
      <div className="prose">
        <h1 style={{ fontFamily: "var(--font-serif)", fontSize: 34, margin: "0 0 10px" }}>
          {t.contributeTitle}
        </h1>
        <p style={{ color: "var(--ink-muted)", fontSize: 16 }}>{t.contributeLead}</p>

        <div className="panel">
          <h2>{lang === "ko" ? "4가지 기여 유형" : "Four Ways to Contribute"}</h2>
          <ol style={{ margin: 0, paddingLeft: 20, display: "grid", gap: 8 }}>
            <li>
              <strong>{lang === "ko" ? "난제 제안" : "Propose an Open Problem"}:</strong>{" "}
              {lang === "ko"
                ? "실제 논문(DOI/arXiv) 출처와 생물학적 의미, 방정식을 담아 `problems/<slug>.json` PR 제출."
                : "Add `problems/<slug>.json` anchored to a peer-reviewed paper or preprint (DOI/arXiv) with clear biological context."}
            </li>
            <li>
              <strong>{lang === "ko" ? "L1 Lean 4 명제·증명" : "Submit an L1 Lean 4 Proof"}:</strong>{" "}
              {lang === "ko"
                ? "`lean/BioProblems/Statements/`(비공허성 증명 포함) 및 `Proofs/`(sorry 0건, 표준 공리 3종) 추가."
                : "Add `lean/BioProblems/Statements/<Name>.lean` (with `theorem nonvacuous`) and `Proofs/<Name>.lean` (0 sorry)."}
            </li>
            <li>
              <strong>{lang === "ko" ? "L2 기호·구간 계산 인증" : "Submit an L2 Certificate"}:</strong>{" "}
              {lang === "ko"
                ? "`certificates/<id>/verify.py`를 추가해 SymPy·FLINT·구간연산으로 재현 가능한 인증서 생성."
                : "Add a deterministic `certificates/<id>/verify.py` script that emits a SHA-256 hashed `certificate.json`."}
            </li>
            <li>
              <strong>{lang === "ko" ? "원문 대조 감사 (Audit)" : "Audit Faithfulness"}:</strong>{" "}
              {lang === "ko"
                ? "형식화된 명제가 원 논문 추측을 충실히 반영하는지 검토하고 반례·누락 가정을 리포트."
                : "Audit whether a formalized statement faithfully captures the source paper's conjecture without hidden weakening."}
            </li>
          </ol>
        </div>

        <div className="panel">
          <h2>{lang === "ko" ? "PR 전 로컬 검증 명령" : "Local Verification Commands"}</h2>
          <pre className="code-block">{localChecks}</pre>
          <div className="detail-actions">
            <a className="btn-primary" href={site.repoUrl} target="_blank" rel="noreferrer">
              GitHub Repository ↗
            </a>
            <a className="btn-secondary" href="/join.txt" target="_blank" rel="noreferrer">
              /join.txt (Agent Protocol)
            </a>
            <a className="btn-secondary" href="/api/problems.json" target="_blank" rel="noreferrer">
              /api/problems.json
            </a>
          </div>
        </div>
      </div>
    </main>
  );
}
