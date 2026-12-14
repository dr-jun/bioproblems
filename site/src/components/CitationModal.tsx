import { useEffect, useState } from "react";
import { Check, Copy, X } from "lucide-react";
import type { Lang, ProblemIndexRecord, ProblemRecord, SiteConfig } from "@/types";
import { tierLabel, UI_TEXT } from "@/i18n";
import { Button } from "./ui/button";

interface CitationModalProps {
  problem: ProblemRecord | ProblemIndexRecord;
  site: SiteConfig;
  lang: Lang;
  onClose: () => void;
}

export function CitationModal({ problem, site, lang, onClose }: CitationModalProps) {
  const t = UI_TEXT[lang];
  const [copied, setCopied] = useState(false);

  useEffect(() => {
    const onKey = (e: KeyboardEvent) => {
      if (e.key === "Escape") onClose();
    };
    window.addEventListener("keydown", onKey);
    return () => window.removeEventListener("keydown", onKey);
  }, [onClose]);

  const citationLine =
    problem.source.citation ||
    `${problem.source.authors.join(", ")} (${problem.source.year}), ${problem.source.target_ref}`;
  const key = `bioproblems_${problem.id.replace(/[^a-z0-9]/g, "_")}_${problem.source.year}`;
  const bibtex = `@misc{${key},
  title        = {{${problem.title}}},
  author       = {${problem.source.authors.join(" and ")}},
  year         = {${problem.source.year}},
  howpublished = {${site.name} Open Biomedical Research Workbench (${site.url}/p/${problem.id})},
  note         = {Primary reference: ${citationLine}. Status: ${problem.status} (${tierLabel(problem.verification_tier, "en")}).},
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
    <div
      className="fixed inset-0 z-50 flex items-center justify-center bg-black/55 p-4 backdrop-blur-[2px]"
      onClick={onClose}
      role="dialog"
      aria-modal="true"
      aria-label={t.citeBtn}
    >
      <div
        className="bg-popover text-popover-foreground animate-float-in w-full max-w-2xl rounded-xl p-5"
        onClick={(e) => e.stopPropagation()}
      >
        <div className="mb-3 flex items-center justify-between gap-2">
          <div>
            <h3 className="text-[15px] font-semibold text-foreground">{t.citeBtn}</h3>
            <p className="mt-0.5 text-[12px] text-muted-foreground">
              {lang === "ko" ? problem.title_ko || problem.title : problem.title}
            </p>
          </div>
          <Button variant="ghost" size="icon-xs" onClick={onClose} aria-label={t.closeBtn}>
            <X className="size-4" />
          </Button>
        </div>

        <pre className="bio-equation-well sg-code scrollbar-thin m-0 max-h-72 overflow-auto rounded-lg p-3.5 text-foreground/90">
          {bibtex}
        </pre>

        <div className="mt-4 flex justify-end gap-2">
          <Button variant="outline" onClick={onClose}>
            {t.closeBtn}
          </Button>
          <Button variant="default" onClick={handleCopy}>
            {copied ? <Check className="size-3.5" /> : <Copy className="size-3.5" />}
            {copied ? t.copySuccess : t.copyBtn}
          </Button>
        </div>
      </div>
    </div>
  );
}
