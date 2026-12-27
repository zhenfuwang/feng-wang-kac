import FengWangKac.BoltzmannDiscountedPairs

/-! # The localized quadratic exponential estimate of Section 5 -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

theorem Centered.row_estimate (hc : Centered μ H) (hN : 0 < N) (hn : n ≤ N)
    (hG : MeasurableSet G) (hp : 3/4 ≤ (law μ n).real G)
    (hi : MemLp H 2 (μ.prod μ)) (ha : (∫ z, H z ^ 2 ∂μ.prod μ) ≤ A)
    (hb : ∀ x ∈ G, ∑ i, rowSquare μ H (x i) ≤ A*N) :
    let f := fun x => exp ((linearScale A / N) * rowEnergy μ H x)
    Integrable (G.indicator f) (law μ n) ∧
    (∫ x, G.indicator f x ∂law μ n) ≤ 2*exp 1 * exp (1/2) := by
  intro f
  obtain ⟨T,hT,hTm,hT0⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (hc.sample_rows hi n))
  have he : G \ T =ᵐ[law μ n] G := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hT0] with x hx
    exact propext (show x ∈ G ∧ x ∉ T ↔ x ∈ G from and_iff_left hx)
  have hp' : 3/4 ≤ (law μ n).real (G \ T) := by
    rwa [Measure.real,measure_congr he]
  have hr (x) (hx : x ∈ G \ T) : HasRows μ H x :=
    (not_not.mp (mt (@hT x) hx.2)).1
  obtain ⟨hu,hv⟩ := hc.row_exponential hN hn (hG.diff hTm) hp' hi ha hr (fun x h => hb x h.1)
  have he' : (G \ T).indicator f =ᵐ[law μ n] G.indicator f := by
    exact indicator_ae_eq_of_ae_eq_set he
  exact ⟨hu.congr he',(integral_congr_ae he').symm.le.trans hv⟩

def quadraticConstant := 2*1*(2*exp (1/2)) + exp 1 * (2*exp 1 * exp (1/2))

/-- Localization with a good set of probability at least three quarters.
The conditional variance need not be uniformly bounded on that set. -/
theorem localized_quadratic (hc : Centered μ H) (hN : 2 ≤ N) (hn : n ≤ N)
    (hG : MeasurableSet G) (hp : 3/4 ≤ (law μ n).real G)
    (hi : Integrable (fun z => H z ^ 2) (μ.prod μ)) (ha : (∫ z, H z ^ 2 ∂μ.prod μ) ≤ A)
    (hb : ∀ x ∈ G, ∑ i, rowSquare μ H (x i) ≤ A*N)
    (hpool : ∀ x ∈ G, ∀ y ∈ G, pool H (x,y) ≤ A*N^2) :
    let f := fun x => exp (pairScale A / 2 * |stat N H x|)
    Integrable (G.indicator f) (law μ n) ∧
    (∫ x, G.indicator f x ∂law μ n) ≤ quadraticConstant := by
  intro f
  have hA := (integral_nonneg (μ := μ.prod μ) (fun z => sq_nonneg (H z))).trans ha
  have h₂ := (memLp_two_iff_integrable_sq hc.measurable.aestronglyMeasurable).mpr hi
  obtain ⟨hu,hu'⟩ := hc.discounted_bound hN hn hG hp h₂ ha hb hpool
  obtain ⟨hv,hv'⟩ := hc.row_estimate (by omega : 0 < N) hn hG hp h₂ ha hb
  let g := fun x : Fin n → α => exp (linearScale A / N * rowEnergy μ H x)
  have he (x) : G.indicator f x ≤
      G.indicator (discounted N μ H A) x + exp 1 * G.indicator g x := by
    by_cases hx : x ∈ G
    · simp only [Set.indicator_of_mem hx]
      exact recover_discount N hA (rowEnergy_nonneg μ H x) (stat N H x)
    simp [hx]
  have hm : Measurable f := by
    have := hc.stat_meas (N := N) (n := n)
    unfold f
    fun_prop
  have hh := hu.add (hv.const_mul (exp 1))
  have hf := hh.mono' (hm.indicator hG).aestronglyMeasurable (ae_of_all _ fun x =>
    (Real.norm_of_nonneg (Set.indicator_nonneg (f := f) (fun _ _ => (exp_pos _).le) x)).le.trans
      (he x))
  refine ⟨hf,(integral_mono hf hh he).trans ?_⟩
  rw [integral_add' hu (hv.const_mul _),integral_const_mul]
  exact add_le_add hu' (mul_le_mul_of_nonneg_left hv' (exp_pos _).le)

end FengWangKac.Boltzmann.Sums
