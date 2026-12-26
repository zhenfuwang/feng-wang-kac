import FengWangKac.OrderedInitialAffine
import FengWangKac.OrderedInitialTop

/-!
# Local boundedness of the highest derivative

At the first step the quartic barrier gives an error of order time
for the squared middle tensor. At the second step its dissipative
term absorbs the contribution of the localized highest tensor.
-/

noncomputable section
open Set Real
open scoped ContDiff

namespace FengWangKac.OrderedInitial.Data
open Bernstein Higher Ordered HigherBernstein

variable {k : ℕ} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
    {K c l L G P R : ℝ} (d : Data k u σ K c)
include d

theorem top_bound (hR : 1 ≤ R) (hl : 0 < l) (hL : 0 < L) (hG : 0 ≤ G)
    (hg : ∀ t, 0 ≤ t → GaussianProfile l L (u t))
    (hgrad : ∀ t, 0 ≤ t → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v)
    (hP : 0 < P) (hb : Differential (k+2) P u σ) :
    ∃ A > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) 1, ∀ y, ‖y‖ ≤ R →
      top (k+2) (bernsteinCutoff R) u t y ≤ A := by
  have hr := zero_lt_one.trans_le hR
  have hK := d.Kpos
  let b := l * exp (-L * (2*R)^2)
  have hb' : 0 < b := by unfold b; positivity
  have hu (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (v : Velocity) : u t v ≤ K :=
    (le_abs_self _).trans (d.prior t ht.1 [] (by simp) v)
  have hp (t) (ht : 0 < t) := (hg t ht.le).pos
  have hlo (t) (ht : 0 < t) (v : Velocity) (hv : ‖v‖ ≤ 2*R) : b ≤ u t v := by
    refine le_trans ?_ ((hg t ht.le).pointwise_bounds (d.classical.space t ht).continuous v).1
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
        (neg_nonpos.mpr hL.le))) hl.le
  have hr' : 0 < 2*R := by positivity
  obtain ⟨J,hJ,hres⟩ := d.mid_local hr
  obtain ⟨D,hD,hlow⟩ := d.mid_evolution hr'
  obtain ⟨M,hM,htop⟩ := top_evolution (Nat.succ_pos _) hP hb d.classical d.smooth
    hK hG hK hR (fun t ht _ => hg t ht) (fun t ht _ => hgrad t ht) hu
    (fun t ht => d.upper _ ht.1)
  have hrp := rate_pos d.cpos hr'
  obtain ⟨A,hA,ha⟩ := InitialSecond.comparison hK hM hK
    (mul_pos hrp (pow_pos hb' 2)) hD.le hJ.le
  refine ⟨A,hA,?_⟩
  intro T hT y hy
  let χ := bernsteinCutoff R
  have hχ : ContDiff ℝ ∞ χ := bernsteinCutoff_smooth R
  have hzero (t : ℝ) (v : Velocity) (hv : 2*R < ‖v‖) : top (k+2) χ u t v = 0 := by
    have he : χ v = 0 := by
      by_contra hne
      have hm := bernsteinCutoff_support hr (show v ∈ Function.support (bernsteinCutoff R) from hne)
      rw [Metric.mem_closedBall,dist_zero_right] at hm
      exact hv.not_ge hm
    rw [top_eq,he,zero_mul,mul_zero]
  have ht' (t : ℝ) (ht : t ∈ Ioc 0 T) : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hT.2⟩
  have hv := d.mid_smooth y
  refine ha hT.1 hT.2 y σ (top (k+2) χ u) (mid k u y) (scaled (k+2) u)
    (top_continuous _ hχ d.smooth hp) hv.continuousOn ?_ ?_ ⟨2*R,fun t _ => hzero t⟩ ?_
    (fun t ht v => ⟨mid_nonneg _ _ _ _ _,hres t (ht' t ht) y hy v⟩)
    (fun t ht => d.frame_upper _ ht.1)
  · intro t ht
    exact ⟨(d.classical.space t ht).mul
      (weighted_regular _ hχ d.classical d.smooth ht (hp t ht)).1,(OrderedInitial.regular hv ht).1⟩
  · intro t ht v
    exact ⟨(d.classical.time t ht v).mul
      ((weighted_regular _ hχ d.classical d.smooth ht (hp t ht)).2 v),(OrderedInitial.regular hv ht).2 v⟩
  · intro t ht v hz
    have he : ‖v‖ ≤ 2*R := le_of_not_gt (fun he => hz.ne' (hzero t v he))
    obtain ⟨hw,hw'⟩ := htop t (ht' t ht) v hz
    refine ⟨scaled_nonneg _ _ _ _,hw,hw',(hlow t ht.1 y v he).trans (add_le_add ?_ le_rfl)⟩
    rw [neg_mul,neg_mul,neg_le_neg_iff,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hrp.le
    have hs : 0 ≤ scaled (k+2) u t v := scaled_nonneg _ _ _ _
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb'.le (hlo t ht.1 v he) 2) hs).trans ?_
    rw [scaled,ratio,← mul_div_assoc,mul_div_cancel₀ _ (pow_ne_zero _ (hp t ht.1 v).ne')]
    exact div_le_self (square_nonneg _ _ _) (one_le_pow₀ (bracket_ge_one _))

theorem local_bound (hl : 0 < l) (hL : 0 < L) (hG : 0 ≤ G)
    (hg : ∀ t, 0 ≤ t → GaussianProfile l L (u t))
    (hgrad : ∀ t, 0 ≤ t → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v)
    (hP : 0 < P) (hb : Differential (k+2) P u σ) (R : ℝ) :
    ∃ M > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) 1, ∀ I : Word, I.length ≤ k+2 →
      ∀ v, ‖v‖ ≤ R → |partialD I (u t) v| ≤ M := by
  let r := max 1 R
  have hr : 1 ≤ r := le_max_left _ _
  have hr' := zero_lt_one.trans_le hr
  obtain ⟨A,hA,ha⟩ := d.top_bound hr hl hL hG hg hgrad hP hb
  have hK := d.Kpos
  let M := A * K * (r+1)^(2*(k+2))
  have hM : 0 < M := by unfold M; positivity
  refine ⟨K + √M,by positivity,?_⟩
  intro t ht I hI v hv
  rcases hI.eq_or_lt with he|he
  · have hv' : ‖v‖ ≤ r := hv.trans (le_max_right _ _)
    have hp := (hg t ht.1.le).pos v
    have hu := (le_abs_self _).trans (d.prior t ht.1.le [] (by simp) v)
    change u t v ≤ K at hu
    have hh := ha t ht v hv'
    rw [top_eq,bernsteinCutoff_one hr' hv',one_mul,scaled,ratio] at hh
    have hx := bracket_pos v
    have hq : orderedSquare (k+2) (u t) v ≤ A * u t v * bracket v^(2*(k+2)) := by
      field_simp at hh
      linarith only [hh]
    refine (word_le he _ v).trans ((sqrt_le_sqrt (hq.trans ?_)).trans (le_add_of_nonneg_left hK.le))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu hA.le)
      (pow_le_pow_left₀ hx.le (InitialSecond.bracket_bound hv') _) (by positivity) (by positivity)
  exact (d.prior t ht.1.le I (Nat.le_of_lt_succ he) v).trans (le_add_of_nonneg_right
    (sqrt_nonneg _))

end FengWangKac.OrderedInitial.Data
