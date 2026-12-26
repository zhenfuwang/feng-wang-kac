import FengWangKac.MovingTestTimeCore

/-!
# A one-sided chain rule with frozen tests

A convex perspective has a supporting plane at the right endpoint of
each subinterval. Dyadic refinement gives an integrated upper bound.
Only the dependence on the test time has to be continuous.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace FengWangKac.Sharp.First

variable {H : ℝ → ℝ} {B : ℝ → ℝ → ℝ} {T : ℝ}

def UpperLaw (H : ℝ → ℝ) (B : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T →
    IntegrableOn (fun s => B s b) (Ioc a b) ∧
    H b - H a ≤ ∫ s in Ioc a b, B s b

private theorem join {a m b : ℝ} (hl : a ≤ m) (hr : m ≤ b) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc a m)) (hg : IntegrableOn g (Ioc m b)) :
    let h := fun s => if s ≤ m then f s else g s
    IntegrableOn h (Ioc a b) ∧
    (∫ s in Ioc a b, h s) = (∫ s in Ioc a m, f s) + ∫ s in Ioc m b, g s := by
  let h := fun s => if s ≤ m then f s else g s
  have h₁ : EqOn h f (Ioc a m) := fun _ hx => if_pos hx.2
  have h₂ : EqOn h g (Ioc m b) := fun _ hx => if_neg (not_le.mpr hx.1)
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr
    (hf.congr_fun h₁.symm measurableSet_Ioc)
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr
    (hg.congr_fun h₂.symm measurableSet_Ioc)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (hl.trans hr)).mp (hi.trans hj), ?_⟩
  have he := intervalIntegral.integral_add_adjacent_intervals hi hj
  rw [intervalIntegral.integral_of_le hl, intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_of_le (hl.trans hr),
    setIntegral_congr_fun measurableSet_Ioc h₁, setIntegral_congr_fun measurableSet_Ioc h₂] at he
  exact he.symm

private theorem refine_upper (hlaw : UpperLaw H B T) (n : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) :
    ∃ q : ℝ → ℝ, IntegrableOn q (Ioc a b) ∧
      H b - H a ≤ (∫ s in Ioc a b, q s) ∧
      ∀ s ∈ Ioc a b, ∃ u ∈ Ioc 0 T,
        ‖u-s‖ ≤ (b-a) * (1/2 : ℝ) ^ n ∧ q s = B s u := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨hi,he⟩ := hlaw a b ha hab hb
    refine ⟨_,hi,he,fun s hs => ⟨b,⟨ha.trans_lt hab,hb⟩,?_,rfl⟩⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2),pow_zero,mul_one]
    exact sub_le_sub_left hs.1.le _
  | succ n ih =>
    let m := (a + b) / 2
    have h₁ : a < m := by unfold m; linarith
    have h₂ : m < b := by unfold m; linarith
    obtain ⟨q₁,i₁,e₁,t₁⟩ := ih ha h₁ (h₂.le.trans hb)
    obtain ⟨q₂,i₂,e₂,t₂⟩ := ih (ha.trans h₁.le) h₂ hb
    obtain ⟨hi,he⟩ := join h₁.le h₂.le i₁ i₂
    refine ⟨_, hi, by rw [he]; linarith only [e₁,e₂], fun s hs => ?_⟩
    by_cases hsm : s ≤ m
    · rw [if_pos hsm, show (b-a) * (1/2 : ℝ) ^ (n+1) = (m-a) * (1/2 : ℝ) ^ n by
        unfold m; ring]
      exact t₁ s ⟨hs.1,hsm⟩
    · rw [if_neg hsm, show (b-a) * (1/2 : ℝ) ^ (n+1) = (b-m) * (1/2 : ℝ) ^ n by
        unfold m; ring]
      exact t₂ s ⟨lt_of_not_ge hsm,hs.2⟩

theorem diagonal (hT : 0 < T) (hlaw : UpperLaw H B T)
    {m : ℝ → ℝ} (hm : IntegrableOn m (Ioc 0 T))
    (hc : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      ContinuousOn (B s) (Ioc 0 T) ∧ ∀ u ∈ Ioc 0 T, ‖B s u‖ ≤ m s) :
    IntegrableOn (fun s => B s s) (Ioc 0 T) ∧
    H T - H 0 ≤ ∫ s in Ioc 0 T, B s s := by
  choose q hi he hstep using fun n => refine_upper hlaw n le_rfl hT le_rfl
  have hlim : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      Tendsto (fun n => q n s) atTop (𝓝 (B s s)) := by
    filter_upwards [hc, ae_restrict_mem measurableSet_Ioc] with s hs hmem
    choose u hu hnu heq using fun n => hstep n s hmem
    have hd := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    have hconv : Tendsto (fun n : ℕ => (T-0)*(1/2 : ℝ)^n) atTop (𝓝 0) := by
      simpa using hd.const_mul (T-0)
    have tu : Tendsto u atTop (𝓝[Ioc 0 T] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) hnu hconv), Eventually.of_forall hu⟩
    exact ((hs.1 s hmem).tendsto.comp tu).congr' (Eventually.of_forall fun n => (heq n).symm)
  have hmeas := fun n => (hi n).aestronglyMeasurable
  constructor
  · apply hm.mono' (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim)
    filter_upwards [hc, ae_restrict_mem measurableSet_Ioc] with s hs hmem
    exact hs.2 s hmem
  · have hbound (n : ℕ) : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ‖q n s‖ ≤ m s := by
      filter_upwards [hc, ae_restrict_mem measurableSet_Ioc] with s hs hmem
      obtain ⟨u,hu,_,heq⟩ := hstep n s hmem
      rw [heq]
      exact hs.2 u hu
    exact ge_of_tendsto (tendsto_integral_of_dominated_convergence m hmeas hm hbound hlim)
      (Eventually.of_forall he)

end FengWangKac.Sharp.First
