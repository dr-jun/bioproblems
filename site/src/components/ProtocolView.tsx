import type { Lang } from "../types";
import { UI_TEXT } from "../i18n";

interface ProtocolViewProps {
  lang: Lang;
}

export function ProtocolView({ lang }: ProtocolViewProps) {
  const t = UI_TEXT[lang];
  return (
    <main className="container section">
      <div className="prose">
        <h1 style={{ fontFamily: "var(--font-serif)", fontSize: 34, margin: "0 0 10px" }}>
          {t.protocolTitle}
        </h1>
        <p style={{ color: "var(--ink-muted)", fontSize: 16 }}>{t.protocolLead}</p>

        <div className="tier-grid">
          <div className="panel" style={{ marginBottom: 0 }}>
            <span className="badge badge-tier-L1-lean">L1 · Lean 4</span>
            <p style={{ fontSize: 13.5, marginTop: 10 }}>
              {lang === "ko"
                ? "Lean 4.33.1 + Mathlib 컴파일, sorry 0건, 표준 공리 3종(propext, Classical.choice, Quot.sound) 전용, 그리고 명제 파일의 비공허성(nonvacuous) 증명 필수."
                : "Compiled in Lean 4.33.1 + Mathlib with 0 sorry, axioms strictly in {propext, Classical.choice, Quot.sound}, and mandatory `theorem nonvacuous` witness."}
            </p>
          </div>
          <div className="panel" style={{ marginBottom: 0 }}>
            <span className="badge badge-tier-L2-certified">L2 · Certified</span>
            <p style={{ fontSize: 13.5, marginTop: 10 }}>
              {lang === "ko"
                ? "확률 PDE·고차 분기 등 현재 Mathlib 범위 밖 영역에 대해 SymPy·FLINT·구간연산으로 결정론적 재현과 SHA-256 인증서를 검증."
                : "Deterministic SymPy, FLINT, or interval-arithmetic verification script (`verify.py`) producing a SHA-256 hashed certificate for PDE/bifurcation regimes beyond current Mathlib."}
            </p>
          </div>
          <div className="panel" style={{ marginBottom: 0 }}>
            <span className="badge badge-tier-L3-reduction">L3 · Reduction</span>
            <p style={{ fontSize: 13.5, marginTop: 10 }}>
              {lang === "ko"
                ? "큰 미해결 바이오 난제를 이미 증명된 구조 보조정리와 핵심 미결 병목으로 동치 분해한 환원 트리."
                : "Explicit reduction tree isolating already-proved structural lemmas from the exact residual open research bottleneck."}
            </p>
          </div>
        </div>

        <h2>
          {lang === "ko"
            ? "1. 명제 축소(Formalization Drift) 및 공허한 참 방지"
            : "1. Preventing Formalization Drift & Vacuous Proofs"}
        </h2>
        <p>
          {lang === "ko"
            ? "형식증명 플랫폼의 가장 치명적인 함정은 원 논문의 어려운 가정을 슬쩍 약화하거나, 가정을 만족하는 예시가 아예 없는 공허한 명제를 증명해 버리는 일입니다. BioProblems는 모든 L1 명제 파일에 실제 양의 모수 예시를 구성하는 `theorem nonvacuous`를 CI 필수 관문으로 강제하며, 명제 작성자·증명자·원문 대조 감사자 역할을 명시적으로 분리 기록합니다."
            : "The primary failure mode of formal benchmarks is proving a weakened proxy or a vacuous statement whose hypotheses are unsatisfiable. BioProblems enforces a compiled `theorem nonvacuous` witness on every L1 Lean statement in CI, pins every entry to an explicit paper equation or conjecture number, and records separate statement-author, prover, and auditor roles."}
        </p>

        <h2>
          {lang === "ko"
            ? "2. 12개 동등 분과 평면 분류 (Flat Equal-12)"
            : "2. Twelve Flat, Equal Biomedical Disciplines"}
        </h2>
        <p>
          {lang === "ko"
            ? "모든 문제는 1단어로 정의된 12개 동등 의생명 분과(종양·줄기세포·약리·뇌과학·생화학·유전체·발달·면역·생리·임상·역학·진화) 중 수학적 핵심 메커니즘이 속한 1개를 주분류로 갖고, 교차 연구 분야는 `cross_disciplines`로 연결합니다."
            : "Every problem receives exactly one primary discipline among 12 flat, uniform-granularity biomedical fields (Oncology, Stem Cells, Pharmacology, Neuroscience, Biochemistry, Genomics, Development, Immunology, Physiology, Clinical, Epidemiology, Evolution), with interdisciplinary connections tracked via `cross_disciplines`."}
        </p>

        <h2>
          {lang === "ko"
            ? "3. 출처 투명성 및 클린룸 독립 재검증 원칙"
            : "3. Transparent Provenance & Clean-Room Re-Verification"}
        </h2>
        <p>
          {lang === "ko"
            ? "모든 문제는 독자 최초 증명(`Original Proof`), 타 플랫폼·문헌에서 이미 해결된 명제를 제3자 풀이 코드 없이 처음부터 새로 증명한 클린룸 독립 재검증(`Independent Re-Verify`), 그리고 미해결·시드 목표(`Open Seed`)로 투명하게 구분 표시합니다. 제3자 증명 코드는 일절 복사하지 않으며, 외부 Apache-2.0 시드 명제는 `NOTICE`에 원출처를 명시합니다."
            : "Every entry transparently distinguishes Original Proofs, Clean-Room Independent Re-Verifications (proved from scratch from the statement alone without inspecting or copying any third-party proof code), and Open Seeds. No third-party proof code is copied, and all Apache-2.0 seeded statements carry full attribution in `NOTICE`."}
        </p>
      </div>
    </main>
  );
}
