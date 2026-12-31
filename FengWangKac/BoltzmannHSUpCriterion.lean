import FengWangKac.BoltzmannHSUpInterval

/-! # Global regularity criteria via viscosity approximations -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
open Viscosity

/-- A regular solution gives the full conclusions if the exceptional set
of one viscosity limit is empty. -/
theorem global_iff (hf : Datum f C a L) (H : Balance γ ν₀ σ k)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (h : S.Limit φ u) :
    singular u = ∅ ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  constructor
  · intro he
    apply h.global_of_ceilings hf hb hg hd
    intro T hT
    obtain ⟨M,_,hm⟩ := limit_bound H hb h (isCompact_Icc (a := (0:ℝ)) (b := T))
      (fun _ hx => hx.1) (by rw [he]; simp)
    exact ⟨M,(ae_restrict_mem measurableSet_Icc).mono hm⟩
  rintro ⟨q,_,hq,_⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨c,K,r,B,he⟩ := hq.solution t ht.1.le
  have hs : Solvable b γ f t := ⟨q,c,K,r,L+1,B,hq.initial,he⟩
  exact disjoint_left.mp (hs.avoids hf hb h) ⟨ht.1.le,le_rfl⟩ ht

/-- Either all approximants remain uniformly bounded for all time, or
every subsequence converging to the selected limit in this sense develops
unbounded peaks near some finite positive time. -/
theorem uniform_iff (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) :
    singular u = ∅ ↔ ∃ M > (0:ℝ), ∀ n, ∀ t ≥ 0, ∀ v, S.path (φ n) t v ≤ M := by
  constructor
  · intro he
    obtain ⟨M,hM,T,_,hm⟩ := scheme_ceiling H hb S
    obtain ⟨K,_,hk⟩ := compact_ceiling H hb h (isCompact_Icc (a := (0:ℝ)) (b := T))
      (fun _ hx => hx.1) (by rw [he]; simp)
    refine ⟨max M K,lt_max_of_lt_left hM,fun n t ht v => ?_⟩
    rcases le_total t T with hs|hs
    · exact (hk n t ⟨ht,hs⟩ v).trans (le_max_right _ _)
    exact (hm (φ n) t hs v).trans (le_max_left _ _)
  rintro ⟨M,hM,hm⟩
  rw [singular_eq H hb h]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro t ⟨ht,he⟩
  obtain ⟨n,s,hs,v,hv⟩ := (he t ht M).exists
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hs
  exact hv.not_ge (hm n s (by linarith only [hs.1]) v)

end FengWangKac.Boltzmann.Continuation.Partial
