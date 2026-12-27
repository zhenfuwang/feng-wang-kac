import FengWangKac.SharpSquareGrowth

/-! # An extended-real lower bound for chi-squared divergence -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.Sharp.Square

variable {n : ℕ} {P : ℝ → Configuration n → ℝ} {F : Configuration n → ℝ}
  {u : ℝ → Velocity → ℝ} {f g : Velocity → ℝ} {x e : Velocity} {t l L : ℝ}

def chiSquare (F : Configuration n → ℝ) (g : Velocity → ℝ) :=
  secondMoment (F - tensorDensity g) g

theorem second_le (hf : Integrable F) (h₁ : (∫ V, F V) = 1) (hg : PositiveDensity g) :
    secondMoment F g ≤ chiSquare F g + 1 := by
  by_cases hc : chiSquare F g = ⊤
  · rw [hc,top_add]
    exact le_top
  let G := tensorDensity (N := n) g
  let R := fun V => (F V - G V)^2 / G V
  let Q := fun V => F V^2 / G V
  have hi : Integrable G := tensorDensity_integrable hg.integrable
  have hp (V : Configuration n) : 0 < G V := tensorDensity_pos hg.pos _
  have hm : (∫ V, G V) = 1 := tensorDensity_mass_one hg.mass
  have hmR : AEStronglyMeasurable R volume :=
    (((hf.sub hi).aemeasurable.pow_const 2).div hi.aemeasurable).aestronglyMeasurable
  have hR : 0 ≤ᵐ[volume] R := ae_of_all _ fun V => div_nonneg (sq_nonneg _) (hp V).le
  have hQ : 0 ≤ᵐ[volume] Q := ae_of_all _ fun V => div_nonneg (sq_nonneg _) (hp V).le
  have hr : Integrable R := (lintegral_ofReal_ne_top_iff_integrable hmR hR).mp hc
  have he : Q = fun V => R V + 2 * F V - G V := by
    funext V
    unfold Q R
    have hh := hp V
    field_simp
    ring
  have hq : Integrable Q := by
    rw [he]
    exact (hr.add (hf.const_mul _)).sub hi
  have h : (∫ V, Q V) = (∫ V, R V) + 1 := by
    rw [he,integral_sub (hr.add'' (hf.const_mul _)) hi,integral_add hr (hf.const_mul _),
      integral_const_mul,hm,h₁]
    ring
  change (∫⁻ V, ENNReal.ofReal (Q V)) ≤ (∫⁻ V, ENNReal.ofReal (R V)) + 1
  rw [← ofReal_integral_eq_lintegral_ofReal hq hQ,← ofReal_integral_eq_lintegral_ofReal hr hR,
    h,ENNReal.ofReal_add (integral_nonneg_of_ae hR) zero_le_one,ENNReal.ofReal_one]

theorem chi_lower (hf : Integrable F) (hm : (∫ V, F V) = 1) (hg : PositiveDensity g)
    {C : ℝ} (hc : 1 ≤ C) (hb : ENNReal.ofReal C ≤ secondMoment F g) :
    ENNReal.ofReal (C - 1) ≤ chiSquare F g := by
  apply ENNReal.le_of_add_le_add_right ENNReal.one_ne_top
  have he : ENNReal.ofReal (C - 1) + 1 = ENNReal.ofReal C := by
    simpa only [ENNReal.ofReal_one,sub_add_cancel] using
      (ENNReal.ofReal_add (sub_nonneg.mpr hc) zero_le_one).symm
  rw [he]
  exact hb.trans (second_le hf hm hg)

theorem Growth.divergence (h : Growth u) (hu : ∀ t, 0 ≤ t → PositiveDensity (u t)) :
    ∃ B > (1:ℝ), ∃ T > (0:ℝ), ∀ t, T ≤ t → ∀ {n : ℕ} (P : ℝ → Configuration n → ℝ),
      IsWeakKacSolution P → P 0 =ᵐ[volume] tensorDensity (u 0) →
        ENNReal.ofReal (B^n - 1) ≤ chiSquare (P t) (u t) := by
  obtain ⟨B,hB,T,hT,hb⟩ := h
  refine ⟨B,hB,T,hT,?_⟩
  intro t ht n P hP h₀
  have ht' := hT.le.trans ht
  exact chi_lower (hP.integrable ht') (hP.mass _ ht') (hu _ ht') (one_le_pow₀ hB.le)
    (hb t ht P hP h₀)

end FengWangKac.Sharp.Square
