import FengWangKac.SharpCommonBell

/-!
# Responses to all common translates of one signed datum

Take the difference of the responses to the positive and negative
parts. Translation commutes directly with the weak formulation.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.Common

variable {n : ℕ} {F X G Y : Configuration n → ℝ} {t : ℝ}

def Response (t : ℝ) (F X : Configuration n → ℝ) : Prop :=
  ∀ w, Signed t (F ∘ shift w) (X ∘ shift w)

theorem Response.signed (h : Response t F X) : Signed t F X := by
  have he : (shift (n := n) 0 : Configuration n → Configuration n) = id := by
    funext V i
    simp [shift_apply]
  simpa only [he,Function.comp_id] using h 0

theorem Response.sub (h : Response t F X) (k : Response t G Y) :
    Response t (fun V => F V - G V) (fun V => X V - Y V) :=
  fun w => (h w).sub (k w)

theorem response_positive (hu : GaussMajor F) (hc : Continuous F) (hp : ∀ V, 0 ≤ F V)
    (h : WeakTransport t F X) : Response t F X := by
  obtain ⟨a,P,ha,hP,hf,hx⟩ := h.path
  intro w
  apply WeakTransport.signed
  refine ⟨(hu.shifted w).input (hc.comp (shift_smooth w).continuous) (fun _ => hp _),
    a,_,ha,solution_shift hP w,?_,?_⟩
  · exact (shift_mp w).quasiMeasurePreserving.ae hf
  exact (shift_mp w).quasiMeasurePreserving.ae hx

theorem response_solution {P : ℝ → Configuration n → ℝ} (hP : IsWeakKacSolution P)
    (h₀ : P 0 =ᵐ[volume] F) (hu : GaussMajor F) (hc : Continuous F)
    (hp : ∀ V, 0 ≤ F V) (t : ℝ) : Response t F (P t) :=
  response_positive hu hc hp (WeakTransport.of_solution hP (hu.input hc hp) h₀ t)

theorem GaussMajor.response (hu : GaussMajor F) (hc : Continuous F) (t : ℝ) :
    ∃ X, Response t F X := by
  let A := fun V => max (F V) 0
  let B := fun V => max (-F V) 0
  obtain ⟨c,hw,K,hK,hb⟩ := hu
  have hA : GaussMajor A := ⟨c,hw,K,hK,fun V => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hb V)⟩
  have hB : GaussMajor B := ⟨c,hw,K,hK,fun V => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (hb V)⟩
  have ha : Continuous A := hc.max continuous_const
  have hb' : Continuous B := hc.neg.max continuous_const
  obtain ⟨X,hX⟩ := (hA.input ha fun _ => le_max_right _ _).transport t
  obtain ⟨Y,hY⟩ := (hB.input hb' fun _ => le_max_right _ _).transport t
  have he : F = (fun V => A V - B V) := by
    funext V
    unfold A B
    rcases le_total (F V) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
    rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  rw [he]
  exact ⟨_,(response_positive hA ha (fun _ => le_max_right _ _) hX).sub
    (response_positive hB hb' (fun _ => le_max_right _ _) hY)⟩

end FengWangKac.Sharp.Common
