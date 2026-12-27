import FengWangKac.BoltzmannExchangeAverage

/-! # A localized comparison with an independent copy by the second moment method -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

theorem second_moment_comparison {S : Set α} {F Z : α → ℝ}
    (hS : MeasurableSet S) (hp : 3/4 ≤ μ.real S) (hF : ∀ y, 0 ≤ F y)
    (hi : Integrable (S.indicator F) μ) (hZ : Integrable (fun y => Z y ^ 2) μ)
    (hv : (∫ y, Z y ^ 2 ∂μ) ≤ A) (hA : 0 < A) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hb : ∀ y ∈ S, Z y ^ 2 ≤ 4*A → a ≤ C * F y) :
    a ≤ 2*C * ∫ y, S.indicator F y ∂μ := by
  let k := a / (4*A)
  have hk : 0 ≤ k := div_nonneg ha (by positivity)
  have he (y : α) :
      S.indicator (fun _ => a) y ≤ C * S.indicator F y + k * Z y ^ 2 := by
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy,Set.indicator_of_mem hy]
      rcases le_total (Z y ^ 2) (4*A) with h|h
      · exact (hb y hy h).trans (le_add_of_nonneg_right (mul_nonneg hk (sq_nonneg _)))
      exact le_trans ((div_mul_cancel₀ a (by positivity : 4*A ≠ 0)).symm.le.trans
        (mul_le_mul_of_nonneg_left h hk)) (le_add_of_nonneg_left (mul_nonneg hC (hF y)))
    simp only [Set.indicator_of_notMem hy,mul_zero,zero_add]
    exact mul_nonneg hk (sq_nonneg _)
  have h := integral_mono ((integrable_const a).indicator hS)
    ((hi.const_mul C).add'' (hZ.const_mul k)) he
  rw [integral_indicator hS,setIntegral_const,smul_eq_mul,
    integral_add (hi.const_mul _) (hZ.const_mul _),integral_const_mul,integral_const_mul] at h
  have hx : k*A = a/4 := by unfold k; field_simp
  linarith only [h,hx,mul_le_mul_of_nonneg_right hp ha,mul_le_mul_of_nonneg_left hv hk]

theorem local_comparison {f : (Fin n → α) → ℝ} {F Z : Copies n α → ℝ}
    (hG : MeasurableSet G) (hp : 3/4 ≤ (law μ n).real G)
    (hm : Measurable f) (hf : ∀ x, 0 ≤ f x) (hF : ∀ z, 0 ≤ F z)
    (hA : 0 < A) (hC : 0 ≤ C)
    (hv : ∀ᵐ x ∂law μ n, x ∈ G → Integrable (fun y => Z (x,y)^2) (law μ n) ∧
      (∫ y, Z (x,y)^2 ∂law μ n) ≤ A)
    (hb : ∀ x ∈ G, ∀ y ∈ G, Z (x,y)^2 ≤ 4*A → f x ≤ C * F (x,y))
    (hi : Integrable ((G ×ˢ G).indicator F) (doubleLaw μ n))
    (he : (∫ z, (G ×ˢ G).indicator F z ∂doubleLaw μ n) ≤ B) :
    Integrable (G.indicator f) (law μ n) ∧
    (∫ x, G.indicator f x ∂law μ n) ≤ 2*C*B := by
  have h₁ := hi.integral_prod_left.const_mul (2*C)
  have hh : ∀ᵐ x ∂law μ n, G.indicator f x ≤
      2*C * ∫ y, (G ×ˢ G).indicator F (x,y) ∂law μ n := by
    filter_upwards [hi.prod_right_ae,hv] with x hx hz
    by_cases h : x ∈ G
    · have hl : (fun y => (G ×ˢ G).indicator F (x,y)) = G.indicator (fun y => F (x,y)) := by
        funext y
        by_cases hy : y ∈ G <;> simp [Set.indicator,h,hy]
      rw [Set.indicator_of_mem h,hl]
      rw [hl] at hx
      exact second_moment_comparison (Z := fun y => Z (x,y)) hG hp (fun _ => hF _)
        hx (hz h).1 (hz h).2 hA (hf x) hC (hb x h)
    rw [Set.indicator_of_notMem h]
    exact mul_nonneg (by positivity)
      (integral_nonneg fun _ => Set.indicator_nonneg (fun z _ => hF z) _)
  have h₂ := h₁.mono' (hm.indicator hG).aestronglyMeasurable
    (hh.mono fun x hx => (Real.norm_of_nonneg
      (Set.indicator_nonneg (fun x _ => hf x) x)).le.trans hx)
  refine ⟨h₂,(integral_mono_ae h₂ h₁ hh).trans ?_⟩
  rw [integral_const_mul,← integral_prod _ hi]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end FengWangKac.Boltzmann.Sums
