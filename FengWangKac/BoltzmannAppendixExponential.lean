import FengWangKac.BoltzmannAppendixSimultaneous

/-! # Exponential comparisons for a scalar moment and a family of spatial maxima -/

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

theorem scalar_growth (hc : ContinuousOn H (Icc (0:ℝ) T))
    (hd : ∀ r ∈ Ioo (0:ℝ) T, HasDerivAt H (J r) r)
    (he : ∀ r ∈ Ioo (0:ℝ) T, J r ≤ d * H r)
    (ht : t ∈ Icc (0:ℝ) T) : H t ≤ exp (d*t) * H 0 := by
  have hm : AntitoneOn (fun r => exp (-d*r) * H r) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun r => exp (-d*r) * (-d*H r + J r)) (convex_Icc _ _)
      ((show Continuous (fun r => exp (-d*r)) by fun_prop).continuousOn.mul hc) ?_ ?_
    · rw [interior_Icc]
      exact fun r hr => (exponential_derivative (-d) (hd r hr).hasDerivWithinAt).mono Ioo_subset_Icc_self
    rw [interior_Icc]
    intro r hr
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith only [he r hr])
  have hh := hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simpa only [mul_zero,exp_zero,one_mul,neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] using hh

theorem maximum_growth (hc : ContinuousOn (Function.uncurry u)
    (Icc 0 T ×ˢ (univ : Set Velocity))) (hd : ∀ t ∈ Icc (0:ℝ) T, ∀ v,
    HasDerivWithinAt (fun r => u r v) (q t v) (Icc 0 T) t)
    (he : ∀ t ∈ Ioc (0:ℝ) T, ∀ v, (∀ y, u t y ≤ u t v) → q t v < d*u t v)
    (h₀ : 0 ≤ d) (hA : 0 ≤ A) (hi : ∀ v, u 0 v ≤ A) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Icc (0:ℝ) T, ∀ v, u t v ≤ B * tail 8 v)
    (ht : t ∈ Icc (0:ℝ) T) (v : Velocity) :
    u t v ≤ exp (d*t) * A := by
  let g := fun r w => A - exp (-d*r) * u r w
  have hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ (univ : Set Velocity)) :=
    continuousOn_const.sub
      ((show Continuous (fun z : ℝ × Velocity => exp (-d*z.1)) by fun_prop).continuousOn.mul hc)
  have hf : FarNonnegative g T := by
    apply far_of_tail hB
    intro r hr w
    have hl : exp (-d*r) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h₀) hr.1)
    have hh := (mul_le_mul_of_nonneg_left (hb r hr w) (exp_pos (-d*r)).le).trans
      (mul_le_of_le_one_left (mul_nonneg hB (tail_pos _ _).le) hl)
    unfold g
    linarith only [hh,hA]
  have hinit (w) : 0 ≤ g 0 w := by simpa [g] using hi w
  by_contra! hv
  have hneg : g t v < 0 := by
    rw [show g t v = A - exp (-d*t)*u t v from rfl,neg_mul,exp_neg,
      sub_neg,lt_inv_mul_iff₀ (exp_pos _)]
    exact hv
  obtain ⟨r,hr,w,_,hm⟩ := negative_minimum hg hinit hf ht hneg
  have hr' := Ioc_subset_Icc_self hr
  have hmax (y) : u r y ≤ u r w := by
    exact (mul_le_mul_iff_right₀ (exp_pos (-d*r))).mp ((sub_le_sub_iff_left A).mp (hm r hr' y))
  have hh := derivative_at_minimum (P := fun y => g y w) hr.1 hr.2
    ((exponential_derivative (-d) (hd r hr' w)).const_sub A) (fun _ hy => hm _ hy w)
  have hn := mul_neg_of_pos_of_neg (exp_pos (-d*r))
    (show -d*u r w + q r w < 0 by linarith only [he r hr w hmax])
  linarith only [hh,hn]

end Regularized
end Appendix

end FengWangKac.Boltzmann
