import FengWangKac.BoltzmannTerminalLimits
import FengWangKac.BoltzmannHSLpCriterion
import FengWangKac.BoltzmannHSLqGlobal

/-! # A closed-interval alternative for the full very soft supercritical range -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Terminal
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}

open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix

theorem restricted (h : Solvable b γ f T) (ht : t ∈ Icc 0 T) :
    Solvable b γ f t := by
  obtain ⟨q,_,_,_,_,_,hi,hq⟩ := h
  exact ⟨q,_,_,_,_,_,hi,restrict_solution hq ht⟩

theorem lifespan (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) :
    (∀ t > 0, Solvable b γ f t) ∨ ∃ T, FiniteLife b γ f T := by
  by_cases hh : ∀ t > 0, Solvable b γ f t
  · exact Or.inl hh
  right
  push_neg at hh
  obtain ⟨T,hT,hT'⟩ := hh
  let E := {t | 0 < t ∧ Solvable b γ f t}
  have hb' : BddAbove E :=
    ⟨T,fun t ht => le_of_not_gt fun h => hT' (restricted ht.2 ⟨hT.le,h.le⟩)⟩
  obtain ⟨τ,hτ,q,_,_,_,_,hi,hq,_⟩ := datum_stopped hf hb hγ (lt_add_one C) hT
  have hm : τ ∈ E := ⟨hτ.1,⟨q,_,_,_,_,_,hi,hq⟩⟩
  refine ⟨sSup E,hτ.1.trans_le (le_csSup hb' hm),fun t ht => ⟨?_,?_⟩⟩
  · intro hs
    obtain ⟨r,hr,hq⟩ := hs.extend hf hb hγ
    exact hr.trans_le (le_csSup hb' (show r ∈ E from ⟨ht.trans hr,hq⟩))
  intro hs
  obtain ⟨r,hr,hs'⟩ := exists_lt_of_lt_csSup (show E.Nonempty from ⟨_,hm⟩) hs
  exact restricted hr.2 ⟨ht.le,hs'.le⟩

/-- The strong alternative gives the complete global rates. In the other case,
the same particle family is entropically chaotic on the closed maximal
interval, and the dissipative continuation exists on the entire half-line. -/
theorem alternative (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ + ν₀ ≤ -2) :
    let Z := particles hf.slice hb.folded hγ
    ∃ u, FisherSolution b γ f u ∧ Relaxes u (equilibriumDensity f) ∧
      (∀ n, 2 ≤ n → WeakMaster b γ f C a (fun t => Z n t)) ∧
      ((∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q Z ∧
          ∀ t ≥ 0, u t =ᵐ[volume] q t) ∨
        ∃ T, FiniteLife b γ f T ∧ ClosedChaos Z u T ∧
          (∀ s ∈ Ioo 0 T, ∃ K > 0, ∀ n, 2 ≤ n → FiniteRate (Z n) u s
            (K*(1+log (n:ℝ))^4/n)) ∧
          Tendsto (ClosedChaos.peak T (entropyAt Z u)) atTop (𝓝 0) ∧
          ∀ j, 0 < j → Tendsto (ClosedChaos.peak T (marginalDistance Z u j)) atTop (𝓝 0)) := by
  intro Z
  obtain ⟨P⟩ := scheme_exists hf hb hγ hg hd hc
  obtain ⟨φ,u,hP⟩ := P.limit_exists
  have hv := version_limit hP
  refine ⟨_,hv.fisher_solution,hv.relaxes hb,?_,?_⟩
  · intro n hn
    simp only [Z,particles,dif_pos hn]
    exact hf.slice.datum.weak_master hn hb.folded hγ.1.le hγ.nonpos
  rcases lifespan hf hb hγ with he|⟨T,he⟩
  · left
    apply hv.global_of_ceilings hf hb hg hd
    intro T hT
    obtain ⟨q,_,K,_,_,_,hi,hq⟩ := he T hT
    refine ⟨K,?_⟩
    unfold Ceiling
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [hv.agreement hq hi ht] with v hv'
    exact hv'.trans_le ((hq.slice _ ht).bounds.upper_const _)
  have h := through_first_loss hP hf.slice hb hγ he
  exact Or.inr ⟨T,he,h,fun s hs => finite_before hP hf.slice hb hγ ((he.2 s hs.1).mpr hs.2),
    h.entropy he.1.le,fun _ hj => h.marginal he.1.le hj⟩

end Continuation.Terminal
end FengWangKac.Boltzmann
