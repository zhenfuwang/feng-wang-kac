import FengWangKac.BoltzmannAppendixFirstHit

/-! # Closing a common threshold for a spatial maximum and a scalar moment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

def Below (u : ℝ → Velocity → ℝ) (H : ℝ → ℝ) (T K : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) T, (∀ v, u t v ≤ K) ∧ H t ≤ K

theorem simultaneous (hk : 0 < K) (hc : ContinuousOn (Function.uncurry u)
    (Icc 0 T ×ˢ (univ : Set Velocity))) (hm : ContinuousOn H (Icc (0:ℝ) T))
    (hi : ∀ v, u 0 v < K) (hh : H 0 < K) (hB : 0 ≤ B)
    (htail : ∀ t ∈ Icc (0:ℝ) T, ∀ v, u t v ≤ B*tail 8 v)
    (hstep : ∀ t ∈ Ioc (0:ℝ) T, Below u H t K → (∀ v, u t v < K) ∧ H t < K) :
    Below u H T K := by
  let U := fun t v => max (u t v) (H t)
  have hu : ContinuousOn (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Velocity)) :=
    hc.sup (hm.comp continuous_fst.continuousOn fun _ hz => hz.1)
  have hw (t) (ht : t ∈ Icc (0:ℝ) T) (v) (hv : K ≤ U t v) :
      ∃ w, ‖w‖ ≤ B/(K/2) ∧ K ≤ U t w := by
    rcases le_max_iff.mp hv with h|h
    · refine ⟨v,?_,hv⟩
      by_contra! he
      have hd := (h.trans (htail t ht v)).trans (tail_small hB (half_pos hk) he.le)
      linarith only [hd,hk]
    exact ⟨0,by rw [norm_zero]; positivity,h.trans (le_max_right _ _)⟩
  have he (s) (hs : s ∈ Icc (0:ℝ) T) (v) : U s v < K := by
    by_contra! hv
    obtain ⟨t,ht,hbound,w,hw⟩ := first_hit hu (fun v => max_lt (hi v) hh) hw hs hv
    have hl : Below u H t K :=
      fun r hr => ⟨fun y => (max_le_iff.mp (hbound r hr y)).1,
        (max_le_iff.mp (hbound r hr 0)).2⟩
    obtain ⟨h₁,h₂⟩ := hstep t ht hl
    exact (max_lt (h₁ w) h₂).ne hw
  exact fun t ht => ⟨fun v => (le_max_left _ _).trans (he t ht v).le,
    (le_max_right _ _).trans (he t ht 0).le⟩

theorem Orbit.uniform_tail (h : Orbit b γ u T s) :
    ∃ D₀ ≥ 0, ∀ t ∈ Icc (0:ℝ) T, ∀ v, profile s (u t) v ≤ D₀*tail 8 v := by
  obtain ⟨K,_,R,_,hk,_,hr,_,hg⟩ := h.profile_bounds
  exact ⟨K*R,mul_nonneg hk.le hr,fun _ ht v =>
    (le_abs_self _).trans ((hg _ ht).1.cap.tail_bound v)⟩

theorem Orbit.physical_tail (h : Orbit b γ u T s) :
    ∃ D₀ ≥ 0, ∀ t ∈ Icc (0:ℝ) T, ∀ v, u t v ≤ D₀*tail 8 v := by
  obtain ⟨D,hD,he⟩ := h.uniform_tail
  refine ⟨D,hD,fun t ht v => le_trans ?_ (he t ht v)⟩
  exact le_mul_of_one_le_left (h.positive ht v).le
    (one_le_exp_iff.mpr (mul_nonneg h.parameter.le (sq_nonneg _)))

end Regularized
end Appendix

end FengWangKac.Boltzmann
