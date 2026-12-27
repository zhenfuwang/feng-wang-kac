import FengWangKac.SharpFirstLogFourth
import FengWangKac.SharpCommonRegularity

/-! # Fourth moments for the shifted logarithmic gradient -/

noncomputable section
open MeasureTheory Real Finset Set
open scoped ContDiff
namespace FengWangKac.Sharp.First

variable {s : Velocity → ℝ} {q : Velocity → Velocity} {h : ℝ}
  {l L G H p M T : ℝ} {u : ℝ → Velocity → ℝ}

theorem fourth_coordinate (x : Velocity) : ‖x‖^4 ≤ 3 * ∑ i, (x i)^4 := by
  have hu := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 3 => (1:ℝ)) (fun i => (x i)^2)
  rw [show ‖x‖^4 = (‖x‖^2)^2 from pow_mul ‖x‖ 2 2,EuclideanSpace.norm_sq_eq]
  simpa only [Real.norm_eq_abs,sq_abs,one_mul,one_pow,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_ofNat,← pow_mul] using hu

theorem fourth_of_moments {C : Fin 3 → ℝ}
    (hh : 0 < h) (hs : Continuous s) (hq : Continuous q) (hn : ∀ v, 0 ≤ s v)
    (hm : ∀ i, Common.Moment s (fun v => h * q v i) 4 (C i)) :
    Fourth s (fun v => ‖q v‖) (3 * (∑ i, C i) / h^4) := by
  let Y (i : Fin 3) (v : Velocity) := (h * q v i)^4 * s v
  have he (i : Fin 3) : (fun v => |h * q v i|^(4:ℝ) * s v) = Y i := by
    funext v
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,Even.pow_abs (by decide : Even 4)]
  have hi (i : Fin 3) : Integrable (Y i) := (he i) ▸ (hm i).int
  have hb (i : Fin 3) : (∫ v, Y i v) ≤ C i := by rw [← he i]; exact (hm i).bound
  have hi' := (integrable_finset_sum univ (fun i _ => hi i)).const_mul (3:ℝ)
  have hu (v : Velocity) : ‖q v‖^4 * s v ≤ 3 * (∑ i, Y i v) / h^4 := by
    simp only [Y,mul_pow,← sum_mul,← mul_sum]
    rw [le_div_iff₀ (by positivity)]
    exact (show _ = h^4 * (‖q v‖^4 * s v) by ring).trans_le
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (fourth_coordinate (q v)) (hn v)) (by positivity : 0 ≤ h^4)).trans_eq (by ring))
  have hd : Integrable (fun v => ‖q v‖^4 * s v) := by
    refine (hi'.div_const (h^4)).mono' ((hq.norm.pow 4).mul hs).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hn v))]
    exact hu v
  refine ⟨hd,(integral_mono hd (hi'.div_const (h^4)) hu).trans ?_⟩
  rw [integral_div,integral_const_mul,integral_finset_sum _ (fun i _ => hi i)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun i _ => hb i)) (by norm_num)) (by positivity)

theorem phi_fourth (d : Reference l L G H u) (hp : 1 < p) (hM : 0 < M)
    (ha : AllPowers u T p M) {n : ℕ} (hn : 1 ≤ n) (hh : 0 < h) (hh' : h ≤ 1)
    (hr : (n:ℝ) * h^2 ≤ 1) {P : ℝ → Configuration n → ℝ} (hw : IsWeakKacSolution P)
    (h₀ : P 0 =ᵐ[volume] tensorDensity (smooth h (u 0))) {g : ℝ → Velocity → ℝ}
    (hg : FirstRegular hn P g) (hpos : ∀ t, 0 ≤ t → ∀ v, 0 ≤ g t v) :
    ∃ B : ℝ, ∀ t ∈ Icc 0 T, let f := smooth h (u t)
      Fourth (g t + f) (fun v => ‖phi (g t) f v‖) B := by
  choose C _ hC using fun i => smder_score d.lower d.upper G H hp hM [] i
    (by norm_num : 1 ≤ (4:ℝ))
  refine ⟨3 * (∑ i, C i) / h^4,fun t ht => ?_⟩
  let f := smooth h (u t)
  have hf : ContDiff ℝ ∞ f := smooth_contDiff (d.diff t ht.1).continuous hh
  have h₁ := hg.smooth t ht.1
  have h₂ : ∀ v, 0 < f v := (d.smoothed hh hh' t ht.1).profile.pos
  have hc : Continuous (phi (g t) f) := by
    rw [← gradient_psi (h₁.differentiable (by simp)) (hf.differentiable (by simp))
      (hpos t ht.1) h₂]
    exact (Bernstein.smooth_gradient (psi_smooth h₁ hf (hpos t ht.1) h₂)).continuous
  refine fourth_of_moments hh (h₁.continuous.add hf.continuous) hc
    (fun v => add_nonneg (hpos t ht.1 v) (h₂ v).le) (fun i => ?_)
  simpa only [List.length_nil,zero_add,pow_one,HigherBernstein.nil] using
    hC i u T d ha hn h hh hh' hr P hw h₀ g hg t ht

end FengWangKac.Sharp.First
