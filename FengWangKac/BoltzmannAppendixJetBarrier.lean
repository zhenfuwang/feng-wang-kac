import FengWangKac.BoltzmannAppendixJetTime

/-! # Exponential comparison by a scalar supporting test at first contact -/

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

def jetCeiling (K d t : ℝ) := exp (d*t)*K

theorem jetCeiling_mono (hk : 0 ≤ K) (hd : 0 ≤ d) (ht : t ≤ T) :
    jetCeiling K d t ≤ jetCeiling K d T :=
  mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hd)) hk

theorem jetCeiling_lower (hk : 0 ≤ K) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    K ≤ jetCeiling K d t := by
  simpa [jetCeiling] using jetCeiling_mono hk hd ht

/-- At a first contact a differentiable scalar minorant suffices, even if
the operator norm has several maximizing directions. -/
theorem jet_comparison {Y H Z : ℝ → Velocity → ℝ}
    (hk : 0 < K) (hd : 0 ≤ d)
    (hc : ContinuousOn (Function.uncurry Y) (Icc 0 T ×ˢ (univ : Set Velocity)))
    (hh : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ (univ : Set Velocity)))
    (hp : ∀ t ∈ Icc (0:ℝ) T, ∀ v, 0 < H t v)
    (hz : ∀ t ∈ Icc (0:ℝ) T, ∀ v, HasDerivWithinAt (fun r => H r v) (-Z t v) (Icc 0 T) t)
    (hi : ∀ v, Y 0 v < K * H 0 v)
    (he : ∃ R, ∀ t ∈ Icc (0:ℝ) T, ∀ v, R ≤ ‖v‖ → Y t v < K * H t v)
    (hcontact : ∀ t ∈ Ioc (0:ℝ) T, ∀ A ≥ K, (∀ y, Y t y ≤ A * H t y) →
      ∀ v, Y t v = A * H t v → ∃ (P : ℝ → ℝ) (p : ℝ),
        (∀ r ∈ Icc (0:ℝ) t, P r ≤ Y r v) ∧ P t = Y t v ∧
        HasDerivWithinAt P p (Icc 0 T) t ∧ Z t v + p / A < d * H t v)
    (ht : t ∈ Icc (0:ℝ) T) (v : Velocity) :
    Y t v < jetCeiling K d t * H t v := by
  let g := fun t y => Y t y - jetCeiling K d t * H t y
  have hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ (univ : Set Velocity)) :=
    hc.sub ((show Continuous (fun z : ℝ × Velocity => jetCeiling K d z.1) by
      unfold jetCeiling
      fun_prop).continuousOn.mul hh)
  have h₀ (y) : g 0 y < 0 := by simpa [g,jetCeiling] using (sub_neg.mpr (hi y))
  obtain ⟨R,hr⟩ := he
  have hf (r) (hu : r ∈ Icc (0:ℝ) T) (y) (hy : 0 ≤ g r y) :
      ∃ w, ‖w‖ ≤ R ∧ 0 ≤ g r w := by
    refine ⟨y,le_of_not_ge fun hn => ?_,hy⟩
    exact (hr r hu y hn).not_ge
      ((mul_le_mul_of_nonneg_right (jetCeiling_lower hk.le hd hu.1) (hp _ hu y).le).trans
        (sub_nonneg.mp hy))
  by_contra! hn
  obtain ⟨r,hu,hm,w,hw⟩ := first_hit hg h₀ hf ht (show 0 ≤ g t v from sub_nonneg.mpr hn)
  have hu' := Ioc_subset_Icc_self hu
  have ha := jetCeiling_lower hk.le hd hu.1.le
  obtain ⟨P,p,hP,heq,hp',hlt⟩ := hcontact r hu _ ha
    (fun y => sub_nonpos.mp (hm r ⟨hu.1.le,le_rfl⟩ y)) w (sub_eq_zero.mp hw)
  have hder := ((exponential_derivative d ((hz r hu' w).const_mul K)).sub hp').mono
    (Icc_subset_Icc_right hu.2)
  have hm' := derivative_at_minimum hu.1 le_rfl hder (by
    intro a h₁
    change exp (d*r)*(K*H r w) - P r ≤ exp (d*a)*(K*H a w) - P a
    have h₂ := hP a h₁
    have h₃ := hm a h₁ w
    unfold g jetCeiling at h₃ hw
    linarith only [h₂,h₃,hw,heq])
  have h₄ := (div_lt_iff₀ (hk.trans_le ha)).mp (lt_sub_iff_add_lt'.mpr hlt)
  unfold jetCeiling at h₄
  linarith only [hm',h₄]

end Regularized
end Appendix

end FengWangKac.Boltzmann
