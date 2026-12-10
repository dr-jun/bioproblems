import type { Lang, ReductionNode } from "../types";
import { statusLabel, tierLabel } from "../i18n";

interface ReductionTreeProps {
  nodes: ReductionNode[];
  lang: Lang;
  onInspectArtifact?: (artifactPath: string) => void;
}

export function ReductionTree({ nodes, lang, onInspectArtifact }: ReductionTreeProps) {
  return (
    <div className="tree-list">
      {nodes.map((node) => {
        const isChild = node.parent !== null;
        return (
          <div
            key={node.id}
            className={`tree-node ${isChild ? "child" : ""} ${node.status}`}
          >
            <div className="tree-node-head">
              <span className="tree-node-id">
                {node.parent ? `${node.parent} → ${node.id}` : node.id}
              </span>
              <div className="badges-row">
                <span className={`badge badge-tier-${node.tier}`}>
                  {tierLabel(node.tier, lang)}
                </span>
                <span className={`badge badge-status-${node.status}`}>
                  {statusLabel(node.status, lang)}
                </span>
              </div>
            </div>
            <div className="tree-node-title">
              {lang === "ko" ? node.label_ko : node.label}
            </div>
            <div className="tree-node-note">{node.note}</div>
            {node.artifact && onInspectArtifact && (
              <div style={{ marginTop: 8 }}>
                <button
                  className="code-tab"
                  onClick={() => onInspectArtifact(node.artifact!)}
                >
                  {node.artifact}
                </button>
              </div>
            )}
          </div>
        );
      })}
    </div>
  );
}
