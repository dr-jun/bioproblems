import { useState } from "react";
import type { Lang, ProblemRecord, SiteConfig } from "../types";
import { UI_TEXT } from "../i18n";

interface CitationModalProps {
  problem: ProblemRecord;
  site: SiteConfig;
  lang: Lang;
  onClose: () => void;
}

export function CitationModal({ problem, site, lang, onClose }: CitationModalProps) {
  const t = UI_TEXT[lang];
  const [copied, setCopied] = useState(false);

  const key = `bioproblems_${problem.id.replace(/[^a-z0-9]/g, "_")}_${problem.source.year}`;
  const bibtex = `@misc{${key},
  title        = {{${problem.title}}},
  author       = {${problem.source.authors.join(" and ")}},
  year         = {${problem.source.year}},
  howpublished = {${site.name} Open Biomedical Research Workbench (${site.url}/p/${problem.id})},
  note         = {Primary reference: ${problem.source.citation}. Status: ${problem.status} (${problem.verification_tier}).},
  url          = {${problem.source.url}}
}`;

  const handleCopy = async () => {
    try {
      await navigator.clipboard.writeText(bibtex);
      setCopied(true);
      setTimeout(() => setCopied(false), 1800);
    } catch {
      setCopied(false);
    }
  };

  return (
    <div className="modal-backdrop" onClick={onClose} role="dialog" aria-modal="true">
      <div className="modal" onClick={(e) => e.stopPropagation()}>
        <h3>{t.citeBtn}</h3>
        <pre className="code-block" style={{ maxHeight: 280 }}>
          {bibtex}
        </pre>
        <div className="detail-actions" style={{ justifyContent: "flex-end" }}>
          <button className="btn-primary" onClick={handleCopy}>
            {copied ? t.copySuccess : t.copyBtn}
          </button>
          <button className="btn-secondary" onClick={onClose}>
            {t.closeBtn}
          </button>
        </div>
      </div>
    </div>
  );
}
