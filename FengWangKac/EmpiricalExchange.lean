import FengWangKac.EmpiricalBasic

/-!
# Sampling a fresh particle under exchangeability

A uniformly sampled label is outside any fixed list of k distinct
labels except with probability k/N. The associated integral therefore
differs from testing a fresh particle by at most 2k/N. The argument
works for every order and requires neither entropy nor independence.
-/

noncomputable section
open MeasureTheory Filter Real Finset
open scoped Topology

namespace FengWangKac.Empirical

variable {N k : ℕ} {D : Configuration N → ℝ} {φ : Velocity → ℝ}

theorem bounded_product {u v : Configuration N → ℝ}
    (hu : ∀ V, |u V| ≤ 1) (hv : ∀ V, |v V| ≤ 1) (V : Configuration N) :
    |u V * v V| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hv V)).trans (hu V)

theorem integrable_test (hi : Integrable D) {u : Configuration N → ℝ}
    (hc : Continuous u) (hb : ∀ V, |u V| ≤ 1) :
    Integrable (fun V => u V * D V) :=
  hi.bdd_mul hc.aestronglyMeasurable ⟨1,fun V => by rw [Real.norm_eq_abs]; exact hb V⟩

theorem integral_average_mul (hi : Integrable D) (hc : Continuous φ) (hb : ∀ v, |φ v| ≤ 1)
    {W : Configuration N → ℝ} (hw : Continuous W) (hu : ∀ V, |W V| ≤ 1) :
    (∫ V, empiricalAverage φ V * W V * D V) =
      (∑ j, ∫ V, φ (V j) * W V * D V) / N := by
  have hterm (j : Fin N) : Integrable (fun V => φ (V j) * W V * D V) :=
    integrable_test hi ((hc.comp (continuous_apply j)).mul hw)
      (bounded_product (fun V => hb (V j)) hu)
  simp only [empiricalAverage,div_mul_eq_mul_div,sum_mul,integral_div]
  rw [integral_finset_sum _ (fun i _ => hterm i)]

private theorem average_diff (hN : 0 < N) (a : Fin N → ℝ) (b : ℝ) :
    |(∑ i, a i) / N - b| ≤ (∑ i, |a i - b|) / N := by
  have he : (∑ i, a i) / N - b = (∑ i, (a i - b)) / N := by
    have hn : (N:ℝ) ≠ 0 := by positivity
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  rw [he,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem average_diff_le (hN : 0 < N) {a : Fin N → ℝ} {b B : ℝ}
    (h : ∀ i, |a i - b| ≤ B) : |(∑ i, a i) / N - b| ≤ B := by
  refine (average_diff hN a b).trans ((div_le_div_of_nonneg_right
    (sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)).trans_eq ?_)
  have hn : (N:ℝ) ≠ 0 := by positivity
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

private theorem average_off_range (hN : 0 < N) {a : Fin N → ℝ} {b : ℝ}
    (ι : Fin k ↪ Fin N) (ha : ∀ i, |a i| ≤ 1) (hb : |b| ≤ 1)
    (he : ∀ i, i ∉ Set.range ι → a i = b) :
    |(∑ i, a i) / N - b| ≤ 2 * k / N := by
  refine (average_diff hN a b).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  let s := univ.map ι
  have hsum : ∑ i, |a i - b| = ∑ i ∈ s, |a i - b| := by
    refine (sum_subset (subset_univ s) ?_).symm
    intro i _ hi
    have hr : i ∉ Set.range ι := by
      rintro ⟨j,rfl⟩
      exact hi (mem_map.mpr ⟨j,mem_univ _,rfl⟩)
    rw [he i hr,sub_self,abs_zero]
  rw [hsum]
  have hu (i : Fin N) : |a i - b| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (ha i) hb).trans_eq (by norm_num))
  refine (sum_le_sum (s := s) fun i _ => hu i).trans_eq ?_
  simp [s,mul_comm]

theorem coordinate_test (hx : ExchangeableDensity D) (hi : Integrable D)
    (hk : k ≤ N) (ι : Fin k ↪ Fin N) {ψ : Fin k → Velocity → ℝ}
    (hc : ∀ i, Continuous (ψ i)) (hb : ∀ i v, |ψ i v| ≤ 1) :
    (∫ V, tensorTest ψ (V ∘ ι) * D V) =
      ∫ W, tensorTest ψ W * marginalDensity hk D W :=
  hx.marginal_of_integrable hi hk ι _ (continuous_tensorTest hc).measurable
    fun W => by rw [Real.norm_eq_abs]; exact abs_tensorTest_le hb W

/-- Every one-coordinate mean agrees with the first marginal. -/
theorem coordinate_one (hx : ExchangeableDensity D) (hi : Integrable D)
    (hN : 1 ≤ N) (hc : Continuous φ) (hb : ∀ v, |φ v| ≤ 1) (j : Fin N) :
    (∫ V, φ (V j) * D V) =
      ∫ W, tensorTest (fun _ : Fin 1 => φ) W * marginalDensity hN D W := by
  let ι : Fin 1 ↪ Fin N := ⟨fun _ => j,fun _ _ _ => Subsingleton.elim _ _⟩
  have h := coordinate_test hx hi hN ι (ψ := fun _ => φ) (fun _ => hc) (fun _ => hb)
  have he (V : Configuration N) : tensorTest (fun _ : Fin 1 => φ) (V ∘ ι) = φ (V j) := by
    simp [tensorTest,ι]
  simp only [he] at h
  exact h

theorem mean_eq (hx : ExchangeableDensity D) (hi : Integrable D)
    (hN : 1 ≤ N) (hc : Continuous φ) (hb : ∀ v, |φ v| ≤ 1) :
    (∫ V, empiricalAverage φ V * D V) =
      ∫ W, tensorTest (fun _ : Fin 1 => φ) W * marginalDensity hN D W := by
  have h := integral_average_mul hi hc hb (W := fun _ => 1) continuous_const (by simp)
  simp only [mul_one, coordinate_one hx hi hN hc hb,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [h]
  have hn : (N:ℝ) ≠ 0 := by positivity
  field_simp

theorem continuous_coordinates {ψ : Fin k → Velocity → ℝ}
    (hc : ∀ i, Continuous (ψ i)) (ι : Fin k ↪ Fin N) :
    Continuous (fun V : Configuration N => tensorTest ψ (V ∘ ι)) :=
  (continuous_tensorTest hc).comp (continuous_pi fun i => continuous_apply (ι i))

/-- The cost of replacing one distinct coordinate by the empirical mean
is at most twice the fraction of labels already in use. -/
theorem fresh_label (hx : ExchangeableDensity D) (hn : 0 ≤ᵐ[volume] D) (hm : (∫ V, D V) = 1)
    (hk : k+1 ≤ N) (ι : Fin k ↪ Fin N) {ψ : Fin (k+1) → Velocity → ℝ}
    (hc : ∀ i, Continuous (ψ i)) (hb : ∀ i v, |ψ i v| ≤ 1) :
    |(∫ V, empiricalAverage (ψ 0) V * tensorTest (fun i : Fin k => ψ i.succ) (V ∘ ι) * D V) -
      (∫ W, tensorTest ψ W * marginalDensity hk D W)| ≤ 2 * k / N := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  let W (V : Configuration N) := tensorTest (fun i : Fin k => ψ i.succ) (V ∘ ι)
  have hw : Continuous W := continuous_coordinates (fun i => hc i.succ) ι
  have hu : ∀ V, |W V| ≤ 1 := fun V => abs_tensorTest_le (fun i => hb i.succ) _
  rw [integral_average_mul hi (hc 0) (hb 0) hw hu]
  refine average_off_range (by omega) ι (fun i =>
    abs_mean_le hn hm (bounded_product (fun V => hb 0 (V i)) hu)) ?_ ?_
  · rw [← coordinate_test hx hi hk (Fin.castLEEmb hk) hc hb]
    exact abs_mean_le hn hm fun V => abs_tensorTest_le hb _
  intro j hj
  let η : Fin (k+1) ↪ Fin N := ⟨Fin.cons j ι,
    Fin.cons_injective_iff.mpr ⟨hj,ι.injective⟩⟩
  rw [← coordinate_test hx hi hk η hc hb]
  apply integral_congr_ae
  filter_upwards with V
  simp only [W,tensorTest,Function.comp_apply,Fin.prod_univ_succ,η,
    Function.Embedding.coeFn_mk,Fin.cons_zero,Fin.cons_succ]

end FengWangKac.Empirical
