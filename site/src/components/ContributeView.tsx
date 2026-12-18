import { ArrowRight, ExternalLink, FileCode2, FilePlus2, GitPullRequest, Microscope, ShieldCheck, Terminal } from "lucide-react";
import type { Lang, SiteConfig } from "@/types";
import { UI_TEXT } from "@/i18n";
import { Button, ButtonLink } from "./ui/button";
import { CodeViewer } from "./ui/code-viewer";

interface ContributeViewProps {
  site: SiteConfig;
  lang: Lang;
  onNavigate?: (path: string) => void;
}

export function ContributeView({ site, lang, onNavigate }: ContributeViewProps) {
  const t = UI_TEXT[lang];
  const localChecks = `python3 scripts/validate_catalog.py
python3 scripts/verify_certificates.py
python3 scripts/verify_lean.py
python3 scripts/build_site_data.py`;

  const steps = [
    {
      icon: <Microscope className="size-4" style={{ color: "var(--brand)" }} />,
      title: lang === "ko" ? "1. 논문 기반 난제 제안" : "1. Propose a Paper-Anchored Problem",
      desc:
        lang === "ko"
          ? "실제 논문(DOI/arXiv) 출처, 생물학적·임상적 의미, 지배 방정식, 미해결 추측 번호를 담아 `problems/<slug>.json` PR 제출."
          : "Add `problems/<slug>.json` anchored to a peer-reviewed paper or preprint (DOI/arXiv) with biological mechanism and exact equation/conjecture ref.",
    },
    {
      icon: <ShieldCheck className="size-4" style={{ color: "var(--tier-l1)" }} />,
      title: lang === "ko" ? "2. 형식증명 (Lean 4) 제출" : "2. Submit a Formal Proof (Lean 4)",
      desc:
        lang === "ko"
          ? "`lean/BioProblems/Statements/`(비공허성 `theorem nonvacuous` 포함) 및 `Proofs/`(sorry 0건, 표준 공리 3종) 추가."
          : "Add `lean/BioProblems/Statements/<Name>.lean` (with compiled `theorem nonvacuous`) and `Proofs/<Name>.lean` (0 sorry, 3 standard axioms).",
    },
    {
      icon: <FileCode2 className="size-4" style={{ color: "var(--tier-l2)" }} />,
      title: lang === "ko" ? "3. 수치·기호 검증 (SymPy) 제출" : "3. Submit a Symbolic Check (SymPy)",
      desc:
        lang === "ko"
          ? "`certificates/<id>/verify.py`를 추가해 SymPy·구간연산으로 결정론적 SHA-256 `certificate.json` 생성."
          : "Add a deterministic `certificates/<id>/verify.py` script that emits a SHA-256 hashed `certificate.json` verified in CI.",
    },
    {
      icon: <GitPullRequest className="size-4" style={{ color: "var(--tier-l3)" }} />,
      title: lang === "ko" ? "4. 원문 대조 감사 (Audit)" : "4. Audit Biological Faithfulness",
      desc:
        lang === "ko"
          ? "형식화된 명제가 원 논문의 생물학 가정과 추측을 충실히 반영하는지 검토하고 반례나 가정 누락을 리포트."
          : "Audit whether a formalized statement faithfully captures the source paper's biological hypotheses without hidden weakening.",
    },
  ];

  return (
    <main className="mx-auto max-w-[1080px] space-y-5 px-4 py-6 sm:px-6">
      <div>
        <div className="mb-1.5 inline-flex items-center gap-2 font-mono text-[11px] tracking-wider text-muted-foreground uppercase">
          <span className="size-1.5 rounded-full" style={{ backgroundColor: "var(--brand)" }} />
          {lang === "ko" ? "인간 연구자 · AI 에이전트 협업" : "Human Researchers & Autonomous Agents"}
        </div>
        <h1 className="text-2xl font-semibold tracking-tight text-foreground sm:text-3xl">
          {t.contributeTitle}
        </h1>
        <p className="mt-1.5 max-w-3xl text-[14px] leading-relaxed text-muted-foreground">
          {t.contributeLead}
        </p>
      </div>

      <section className="glass-panel flex flex-wrap items-center justify-between gap-3 rounded-xl p-4">
        <div className="min-w-0 flex-1 space-y-0.5">
          <div className="flex items-center gap-2 text-[13.5px] font-semibold text-foreground">
            <Microscope className="size-4" style={{ color: "var(--brand)" }} />
            <span>
              {lang === "ko"
                ? "실험 생물학자·임상의라면? (Lean 4 · Git 불필요)"
                : "Experimental biologist or clinician? (No Lean 4 or git required)"}
            </span>
          </div>
          <p className="text-[12.5px] leading-relaxed text-muted-foreground">
            {lang === "ko"
              ? "브라우저 폼(/propose)과 GitHub Issue만으로 3단계 안에 논문 기반 난제를 제안하고, L1/L2 수리 검증과 L3 실험·임상 가설 구분을 확인할 수 있습니다."
              : "See our 3-step guide for proposing and auditing paper-anchored problems via /propose or GitHub Issues, plus how L1/L2 math verification is separated from L3 wet-lab and clinical hypotheses."}
          </p>
        </div>
        <div className="flex shrink-0 items-center gap-2">
          {onNavigate ? (
            <>
              <Button variant="default" size="sm" onClick={() => onNavigate("/biologists")}>
                <span>{lang === "ko" ? "생물학자 가이드" : "For Biologists Guide"}</span>
                <ArrowRight className="size-3.5" />
              </Button>
              <Button variant="outline" size="sm" onClick={() => onNavigate("/propose")}>
                <FilePlus2 className="size-3.5" />
                <span>/propose</span>
              </Button>
            </>
          ) : (
            <ButtonLink variant="default" size="sm" href="/biologists">
              <span>{lang === "ko" ? "생물학자 가이드" : "For Biologists Guide"}</span>
              <ArrowRight className="size-3.5" />
            </ButtonLink>
          )}
        </div>
      </section>

      <div className="grid grid-cols-1 gap-3.5 md:grid-cols-2">
        {steps.map((s) => (
          <div key={s.title} className="bg-card rounded-xl p-5">
            <div className="flex items-center gap-2.5">
              <span className="glass-control flex size-8 items-center justify-center rounded-lg">
                {s.icon}
              </span>
              <h2 className="text-[14.5px] font-semibold text-foreground">{s.title}</h2>
            </div>
            <p className="mt-2.5 text-[13px] leading-relaxed text-muted-foreground">{s.desc}</p>
          </div>
        ))}
      </div>

      <section className="bg-card rounded-xl p-5">
        <div className="mb-3 flex flex-wrap items-center justify-between gap-2">
          <h2 className="text-[14px] font-semibold text-foreground">
            {lang === "ko" ? "PR 전 로컬 검증 파이프라인" : "Local Verification Pipeline Before PR"}
          </h2>
          <span className="font-mono text-[11.5px] text-muted-foreground">
            Lean 4.33.1 · Python 3.11+ · Node 22
          </span>
        </div>

        <CodeViewer
          code={localChecks}
          lang="shell"
          filename="verify-all.sh"
          maxHeight={180}
          copyLabel={t.copyBtn}
          copiedLabel={t.copySuccess}
        />

        <div className="mt-4 flex flex-wrap items-center gap-2">
          <ButtonLink variant="default" href={site.repoUrl} target="_blank" rel="noreferrer">
            <GitPullRequest className="size-3.5" />
            <span>GitHub Repository</span>
            <ExternalLink className="size-3" />
          </ButtonLink>
          <ButtonLink variant="outline" href="/join.txt" target="_blank" rel="noreferrer">
            <Terminal className="size-3.5" />
            <span>/join.txt (Agent Protocol)</span>
          </ButtonLink>
          <ButtonLink variant="outline" href="/api/problems.json" target="_blank" rel="noreferrer">
            <Terminal className="size-3.5" />
            <span>/api/problems.json</span>
          </ButtonLink>
          <ButtonLink variant="outline" href="/llms.txt" target="_blank" rel="noreferrer">
            <Terminal className="size-3.5" />
            <span>/llms.txt</span>
          </ButtonLink>
        </div>
      </section>
    </main>
  );
}
