'use client'

import { useMemo, useState } from 'react'
import { Search } from 'lucide-react'
import type { ProofModule } from '@/config/proofs'
import { ProofCard } from '@/components/ProofCard'

interface ProofExplorerProps {
  modules: ProofModule[]
  categories: Record<string, { modules: number; theorems: number }>
}

const PRIMARY_FILTERS = [
  'Featured',
  'All',
  'Zoo Core',
  'AI',
  'Agent',
  'Governance',
  'Consensus',
  'Contract',
  'Crypto',
  'DeFi',
  'Protocol',
]

export function ProofExplorer({ modules, categories }: ProofExplorerProps) {
  const [activeFilter, setActiveFilter] = useState<string>('Featured')
  const [query, setQuery] = useState<string>('')

  const filterButtons = useMemo(() => {
    const existing = new Set(Object.keys(categories))
    const ordered = PRIMARY_FILTERS.filter(
      (f) => f === 'Featured' || f === 'All' || existing.has(f)
    )
    const remaining = Array.from(existing)
      .filter((c) => !ordered.includes(c))
      .sort()
    return [...ordered, ...remaining]
  }, [categories])

  const filteredModules = useMemo(() => {
    const q = query.trim().toLowerCase()
    return modules.filter((m) => {
      if (!q) {
        if (activeFilter === 'Featured') return m.featured
        if (activeFilter !== 'All' && m.category !== activeFilter) return false
        return true
      }
      if (activeFilter !== 'Featured' && activeFilter !== 'All' && m.category !== activeFilter) {
        return false
      }
      const inMeta =
        m.module.toLowerCase().includes(q) ||
        m.title.toLowerCase().includes(q) ||
        m.summary.toLowerCase().includes(q) ||
        m.category.toLowerCase().includes(q) ||
        m.zips.some((z) => z.toLowerCase().includes(q))
      if (inMeta) return true
      return m.theorems.some((t) => t.name.toLowerCase().includes(q))
    })
  }, [modules, activeFilter, query])

  const filteredTheoremTotal = useMemo(
    () => filteredModules.reduce((sum, m) => sum + m.theoremCount, 0),
    [filteredModules]
  )

  return (
    <section aria-label="Lean 4 proof modules">
      <div className="flex flex-col md:flex-row md:items-center justify-between gap-4 mb-6">
        <div className="relative flex-1 max-w-md">
          <Search className="h-4 w-4 text-muted-foreground absolute left-3 top-1/2 -translate-y-1/2 pointer-events-none" />
          <input
            type="search"
            value={query}
            onChange={(e) => setQuery(e.target.value)}
            placeholder="Filter modules, theorem names, or ZIP/HIP IDs..."
            className="w-full pl-9 pr-3 py-2 text-sm font-mono bg-background border border-border rounded-md text-foreground placeholder:text-muted-foreground focus:outline-none focus:border-foreground transition-colors"
          />
        </div>
        <p className="text-xs font-mono text-muted-foreground">
          Showing {filteredModules.length} modules · {filteredTheoremTotal} machine-checked theorems
        </p>
      </div>

      <div className="flex flex-wrap gap-1.5 mb-8">
        {filterButtons.map((cat) => {
          const isActive = activeFilter === cat
          const count =
            cat === 'Featured'
              ? modules.filter((m) => m.featured).length
              : cat === 'All'
                ? modules.length
                : categories[cat]?.modules ?? 0
          return (
            <button
              key={cat}
              type="button"
              onClick={() => setActiveFilter(cat)}
              className={`px-3 py-1 text-xs font-mono rounded-md border transition-colors cursor-pointer ${
                isActive
                  ? 'bg-foreground text-background border-foreground'
                  : 'bg-background text-muted-foreground border-border hover:text-foreground hover:border-foreground/50'
              }`}
            >
              {cat} ({count})
            </button>
          )
        })}
      </div>

      {filteredModules.length > 0 ? (
        <div className="grid gap-4 md:grid-cols-2 lg:grid-cols-3">
          {filteredModules.map((proof) => (
            <ProofCard key={proof.id} proof={proof} />
          ))}
        </div>
      ) : (
        <div className="rounded-lg border border-border p-12 text-center">
          <p className="text-sm font-mono text-muted-foreground">
            No Lean 4 modules or theorems match &ldquo;{query}&rdquo;.
          </p>
        </div>
      )}
    </section>
  )
}
