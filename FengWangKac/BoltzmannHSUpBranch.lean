import FengWangKac.BoltzmannHSUpFull
import FengWangKac.BoltzmannHSLpPersistence

/-! # The canonical strong branch before a hypothetical singular time -/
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

/-- The common value of the strong solutions at each time where they exist.
Values after a loss of regularity are unused. -/
def branch (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (t : ℝ) := by
  classical
  exact if h : Solvable b γ f t then h.choose t else f

theorem branch_eq (hb : b.Folded) (hγ : VerySoft γ)
    (hu : LogSolution b γ u T c C a A L) (hi : u 0 = f) :
    EqOn (branch b γ f) u (Icc 0 T) := by
  intro t ht
  have ht' := restrict_solution hu ht
  have he : Solvable b γ f t := ⟨u,c,C,a,A,L,hi,ht'⟩
  rw [branch,dif_pos he]
  obtain ⟨_,_,_,_,_,hj,hq⟩ := he.choose_spec
  exact regular_unique hq ht' hb hγ (hj.trans hi.symm) (right_mem_Icc.mpr ht.1)

theorem Solvable.branch_solution (he : Solvable b γ f T) (hb : b.Folded) (hγ : VerySoft γ) :
    branch b γ f 0 = f ∧ ∃ c K r A B, LogSolution b γ (branch b γ f) T c K r A B := by
  obtain ⟨u,c,K,r,A,B,hi,hu⟩ := he
  have h := branch_eq hb hγ hu hi
  have h₀ := h (left_mem_Icc.mpr hu.time)
  refine ⟨h₀.trans hi,c,K,r,A,B,hu.time,fun t ht => (h ht).symm ▸ hu.slice t ht,
    fun v => IntervalIntegrable.congr ?_ (hu.integrable v),?_⟩
  · rw [uIoc_of_le hu.time]
    intro t ht
    dsimp only
    rw [h (Ioc_subset_Icc_self ht)]
  intro v t ht
  rw [h ht,h₀,hu.equation v t ht]
  refine congrArg (_ + ·) (intervalIntegral.integral_congr ?_)
  rw [uIcc_of_le ht.1]
  intro r hr
  dsimp only
  rw [h (Icc_subset_Icc_right ht.2 hr)]

/-- A positive finite endpoint of the maximal initial lifespan. -/
def FiniteLife (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (T : ℝ) :=
  0 < T ∧ ∀ t > 0, (Solvable b γ f t ↔ t < T)

namespace FiniteLife

variable (he : FiniteLife b γ f T)
include he

theorem before (hb : b.Folded) (hγ : VerySoft γ) (ht : t ∈ Ioo 0 T) :
    branch b γ f 0 = f ∧ ∃ c K r A B, LogSolution b γ (branch b γ f) t c K r A B :=
  ((he.2 t ht.1).mpr ht.2).branch_solution hb hγ

theorem hit (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hs : s ∈ Ioo 0 T) (hp : 0 < p) (hε : 0 < ε) :
    ∃ t ∈ Ioo s T, ∃ v, (branch b γ f t v)^(-p) < ε := by
  obtain ⟨_,_,K,_,_,_,hu⟩ := he.before hb.folded hγ hs
  obtain ⟨R,hR,hC,hK,hr⟩ := ((eventually_gt_atTop (0:ℝ)).and ((eventually_gt_atTop C).and
    ((eventually_gt_atTop K).and ((tendsto_rpow_neg_atTop hp).eventually
      (gt_mem_nhds hε))))).exists
  obtain ⟨τ,hτ,q,c,K',r,B,hi,hq,ha⟩ := datum_stopped hf hb hγ (hC.trans (lt_add_one R)) he.1
  have ht := (he.2 τ hτ.1).mp ⟨q,c,K',r,L+1,B,hi,hq⟩
  obtain ⟨v,hv⟩ := ha ht 1 one_pos
  have hh := (add_le_add_iff_right _).mp hv
  rw [← branch_eq hb.folded hγ hq hi (right_mem_Icc.mpr hτ.1.le)] at hh
  have hs' : s < τ := by_contra fun hle => hK.not_ge (hh.trans
    ((hu.slice _ ⟨hτ.1.le,le_of_not_gt hle⟩).bounds.upper_const v))
  exact ⟨τ,⟨hs',ht⟩,v,(Real.rpow_le_rpow_of_nonpos hR hh (neg_nonpos.mpr hp.le)).trans_lt hr⟩

end FiniteLife

end FengWangKac.Boltzmann.Continuation.Partial
