import FengWangKac.BoltzmannHSLSeed
import FengWangKac.BoltzmannHSLStages

/-! # The uniform late Gaussian lower bound for hard spheres -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HSL

variable {v w x y z p h d v₀ y₀ x₀ : Velocity} {e σ : Direction} {f g ψ : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {A B C D E K L M R T a b c m r s t δ ε ρ τ η : ℝ}


theorem shifted_cover (hy : ‖y₀‖ ≤ B) (hρ : 0 < ρ) (v : Velocity) :
    ∃ j : ℕ, ‖v-y₀‖ ≤ ρ*Spread.radius j ∧
      (2:ℝ)^j ≤ 1 + 16*(ρ⁻¹)^2*(B^2 + ‖v‖^2) := by
  obtain ⟨j,hv,hj⟩ := Spread.cover (ρ⁻¹ • (v-y₀))
  rw [norm_smul,Real.norm_of_nonneg (by positivity)] at hv hj
  refine ⟨j,(inv_mul_le_iff₀ hρ).mp hv,hj.trans ?_⟩
  have hu : ‖v-y₀‖^2 ≤ 2*(B^2+‖v‖^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add le_rfl hy)) 2).trans ?_
    nlinarith [sq_nonneg (B-‖v‖)]
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (ρ⁻¹))]

theorem gaussian_of_levels (hρ : 0 < ρ) (hm : m ∈ Ioc (0:ℝ) 1)
    (hk : K ∈ Ioc (0:ℝ) (1/4)) (B L : ℝ) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
      ∀ (y₀ : Velocity), ‖y₀‖ ≤ B → ∀ (f : Velocity → ℝ),
        (∀ᵐ v, ∀ j : ℕ, ‖v-y₀‖ ≤ ρ * Spread.radius j →
          exp (-L) * Spread.height K m j ≤ f v) →
        ∀ᵐ v, bell c A v ≤ f v := by
  obtain ⟨D,hD,hd⟩ := Spread.height_lower hk hm
  refine ⟨exp (-L)*exp (-D*(1+16*(ρ⁻¹)^2*B^2)),16*D*(ρ⁻¹)^2,by positivity,
    by positivity,fun y₀ hy f hf => ?_⟩
  filter_upwards [hf] with v hv
  obtain ⟨j,hj,ht⟩ := shifted_cover hy hρ v
  refine le_trans ?_ (hv j hj)
  rw [bell,mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left ((exp_le_exp.mpr ?_).trans (hd j)) (exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left ht hD.le]

/-- Uniform in the solution, horizon and Gaussian decay rate. The construction
uses only normalization, energy and the upper amplitude for the constants. -/
theorem uniform_late (C E : ℝ) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ {u : ℝ → Velocity → ℝ} {T a : ℝ},
      Window u T C a E → 1 ≤ T → ∀ᵐ v, bell c A v ≤ u T v := by
  obtain ⟨B,ρ,m,hB,hρ,hm,hs⟩ := uniform_seed C E
  have hk := stepFactor_mem (stageCost_nonneg (zero_le_one.trans hB) E) hρ.1
  obtain ⟨c,A,hc,hA,he⟩ := gaussian_of_levels hρ.1 hm hk B (stageCost B E)
  refine ⟨c,A,hc,hA,?_⟩
  intro u T a hu ht
  obtain ⟨y₀,hy,hl⟩ := hs hu ht
  exact he y₀ hy (u T) (hu.final_levels ht hy hρ hm hl)

theorem strip_late (C E : ℝ) :
    ∃ c > 0, ∃ A > 0, ∀ {u : ℝ → Velocity → ℝ} {T a : ℝ},
      HSE.Strip u T C a E → 1 ≤ T → ∀ᵐ v, bell c A v ≤ u T v := by
  obtain ⟨c,A,hc,hA,he⟩ := uniform_late C E
  exact ⟨c,hc,A,hA,fun hu ht => he (window_of_strip hu) ht⟩

/-- The only lower datum needed in the envelope interface is the initial one. -/
theorem envelopes (hu : SphereEvolution u E) (hc : 0 < c) (hA : 0 < A)
    (hC : 0 < C) (ha : 0 < a) (h₀ : ∀ᵐ v, bell c A v ≤ u 0 v)
    (hup : ∀ t, 0 ≤ t → ∀ᵐ v, u t v ≤ bell C a v) :
    ∃ c₁ A₁ : ℝ, SphereEnvelopes u c A c₁ A₁ C a := by
  obtain ⟨c₁,A₁,hc₁,hA₁,he⟩ := uniform_late C E
  refine ⟨c₁,A₁,hc,hA,hc₁,hA₁,hC,ha,h₀,fun t ht => ?_,hup⟩
  have ht' := zero_le_one.trans ht
  exact he (a := a) ⟨ht',hC,ha,hu.measurable,fun _ h => hu.kinetic _ h.1,
    fun _ h => hup _ h.1,hu.equation _ ht'⟩ ht

end HSL
end FengWangKac.Boltzmann
