import FengWangKac.BoltzmannHSLwdSquare

/-! # Integrated radial loss and comparison with the spherical mismatch -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

open Fisher
variable {x₀ y₀ u₁ u₂ : SphereFunction} {α : ℝ} {z₀ : Directions}

def charge (b : Angular) (g : SphereFunction) :=
  ∫ z, b (dot z.1 z.2) * mismatch (g z.1) (g z.2) ∂directions

theorem mismatch_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : 0 ≤ mismatch a c :=
  div_nonneg (sq_nonneg _) (add_pos ha hc).le

theorem mismatch_abs {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : mismatch a c ≤ ‖a-c‖ := by
  rw [mismatch,div_le_iff₀ (add_pos ha hc),Real.norm_eq_abs,← sq_abs,sq]
  exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩)
    (abs_nonneg _)

theorem charge_nonneg (b : Angular) (hg : Positive g) : 0 ≤ charge b g :=
  integral_nonneg fun _ => mul_nonneg (b.nonneg _) (mismatch_pos (hg _) (hg _))

theorem charge_int (hb : First b) (hg : Positive g) (hr : Regular g) :
    Integrable (fun z : Directions => b (dot z.1 z.2) * mismatch (g z.1) (g z.2)) directions := by
  obtain ⟨L,hL⟩ := hr
  have hm : Measurable (fun z : Directions => dot z.1 z.2) :=
    ((continuous_subtype_val.comp continuous_fst).inner (𝕜 := ℝ)
      (continuous_subtype_val.comp continuous_snd)).measurable
  refine ((angular_cost_integrable hb).mul_const L).mono'
    ((b.measurable.comp hm).mul (show Measurable
      (fun z : Directions => mismatch (g z.1) (g z.2)) by unfold mismatch; fun_prop)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (mul_nonneg (b.nonneg _) (mismatch_pos (hg _) (hg _))),
    mul_assoc,mul_comm (arccos _)]
  exact mul_le_mul_of_nonneg_left ((mismatch_abs (hg _) (hg _)).trans (hL.angle _ _)) (b.nonneg _)

theorem radial_comparison (hb : First b) (ht : 0 < τ) (hg : Positive g) (hf : Positive f)
    (hv : Variation b τ α g x₀ f y₀) :
    scalarFI g x₀ - τ * (α^2 / 2) * charge b g ≤ scalarFI f y₀ := by
  have hu := integral_mono ((charge_int hb hg hv.regular).const_mul (-(α^2/2)))
    (excess_integrable hb hg hv.regular hv.slope α) (radial_pointwise b α hg x₀)
  rw [integral_const_mul] at hu
  refine le_trans ?_ (scalar_comparison hb hg hf hv)
  unfold charge
  rw [sub_eq_add_neg,neg_mul_eq_neg_mul,← mul_neg, mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hu ht.le)

end ParticleFI
end FengWangKac.Boltzmann
