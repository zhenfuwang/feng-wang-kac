import FengWangKac.BoltzmannHSUGain
import FengWangKac.BoltzmannHSETight

/-! # Uniform integrability of polynomially loaded densities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

def tailFactor (b : ℝ) := 2 + 1/b

theorem tailFactor_pos (ha : 0 < a) : 0 < tailFactor a := by unfold tailFactor; positivity

theorem grow_line (ha : 0 < a) (x : ℝ) :
    1+x ≤ tailFactor a * exp (a*x^2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (tailFactor_pos ha).le)
  unfold tailFactor
  have h : a * (1/a) = 1 := by field_simp
  linarith only [congrArg (fun z => z * x^2) h, sq_nonneg (x-1), sq_nonneg x,
    mul_nonneg ha.le (sq_nonneg x),show 0 ≤ 1/a by positivity]

theorem line_price (n : ℕ) (ha : 0 < a) (hδ : 0 < δ) (v : Velocity) :
    (1+‖v‖) * load n a v ≤ δ * exp ((4*a)*‖v‖^2) + (tailFactor a)^2 / δ := by
  apply (mul_le_mul (grow_line ha _) (load_exp n ha.le v)
    (load_pos n ha.le v).le (by have := tailFactor_pos ha; positivity)).trans
  let z := exp (a*‖v‖^2)
  have he : exp ((4*a)*‖v‖^2) = z^4 := by
    rw [show 4*a*‖v‖^2 = a*‖v‖^2 + a*‖v‖^2 + a*‖v‖^2 + a*‖v‖^2 by ring,
      exp_add,exp_add,exp_add]
    unfold z
    ring
  rw [he]
  change tailFactor a * z * z ≤ _
  have hZ : 0 < z := exp_pos _
  have hL := tailFactor_pos ha
  field_simp
  linarith only [sq_nonneg (δ*z^2 - tailFactor a),show 0 ≤ δ*tailFactor a*z^2 by positivity]

theorem line_le (n : ℕ) (ha : 0 < a) (hδ : 0 < δ) (hf : Finite f) (v : Velocity) :
    line (loaded n a f) v ≤ δ * boosted (4*a) f v + ((tailFactor a)^2 / δ) * f v := by
  unfold line loaded boosted
  linarith only [mul_le_mul_of_nonneg_right (line_price n ha hδ v) (hf.pos v)]

theorem line_bound (ha : 0 < a) (hf : Finite f) (hm : (∫ v, f v) = 1)
    (h : Moment (4*a) f) (hn : Finite (loaded n a f)) :
    (∫ v, line (loaded n a f) v) ≤ 2 + (tailFactor a)^2 := by
  have h₁ := h.integrable.const_mul 1
  have h₂ := hf.density.const_mul ((tailFactor a)^2/1)
  refine (integral_mono hn.line_int (h₁.add'' h₂) (line_le n ha zero_lt_one hf)).trans ?_
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,hm,mul_one,div_one,one_mul]
  exact add_le_add h.bound le_rfl

theorem tail_le (n : ℕ) (ha : 0 < a) (hδ : 0 < δ)
    (hL : L = (tailFactor a)^2/δ) (hf : Finite f) (v : Velocity) :
    line (trunc (K*L/δ) (loaded n a f)) v ≤
      2*δ * boosted (4*a) f v + L * trunc K f v := by
  have hL' : 0 < L := by rw [hL]; have := tailFactor_pos ha; positivity
  have hp : 0 ≤ boosted (4*a) f v := mul_nonneg (exp_pos _).le (hf.pos v)
  have hp' := (hf.trunc K).pos v
  by_cases hv : K*L/δ ≤ loaded n a f v
  · have h := line_le n ha hδ hf v
    rw [← hL] at h
    have he : line (trunc (K*L/δ) (loaded n a f)) v = line (loaded n a f) v := by
      simp [line,trunc,hv]
    rw [he,trunc]
    split_ifs with hv'
    · linarith only [h,mul_nonneg hδ.le hp]
    have hk := ((mul_le_mul_of_nonneg_left (not_le.mp hv').le hL'.le).trans_eq
      (mul_comm L K)).trans ((div_le_iff₀ hδ).mp hv)
    have hy : loaded n a f v ≤ boosted (4*a) f v := by
      apply mul_le_mul_of_nonneg_right _ (hf.pos v)
      exact (load_exp n ha.le v).trans (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith : a ≤ 4*a) (sq_nonneg _)))
    linarith only [h,hk,mul_le_mul_of_nonneg_left hy hδ.le]
  have hz : line (trunc (K*L/δ) (loaded n a f)) v = 0 := by simp [line,trunc,hv]
  rw [hz]
  positivity

theorem tail_bound (ha : 0 < a) (hδ : 0 < δ) (hL : L = (tailFactor a)^2/δ)
    (hf : Finite f) (hn : Finite (loaded n a f)) (hm : Moment (4*a) f)
    (hh : (∫ v, trunc K f v) ≤ 4*δ/L) :
    (∫ v, line (trunc (K*L/δ) (loaded n a f)) v) ≤ 8*δ := by
  have hL' : 0 < L := by rw [hL]; have := tailFactor_pos ha; positivity
  have h₁ := hm.integrable.const_mul (2*δ)
  have h₂ := (hf.trunc K).density.const_mul L
  refine (integral_mono (hn.trunc _).line_int (h₁.add'' h₂) (tail_le n ha hδ hL hf)).trans ?_
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left hm.bound hδ.le,(le_div_iff₀ hL').mp hh]

theorem uniform_blast (hf : TwoGaussians f c C a A) (E : ℝ) (hη : 0 < η) :
    ∃ b ∈ Ioc (0:ℝ) a, ∃ D > (0:ℝ), ∀ T C' a' u, HSE.Strip u T C' a' E → u 0 = f →
      ∀ t ∈ Icc 0 T, ∀ n M, (∀ v, loaded n b (u t) v ≤ M) → ∀ v,
      Cost (blast v (loaded n b (u t))) ((4*π) * (1+‖v‖) * (D + η*M)) := by
  obtain ⟨d,hd,hm⟩ := uniform_moment hf E
  let b := d/4
  have hb : 0 < b := div_pos hd.1 (by norm_num)
  have hba : b ≤ a := by unfold b; linarith only [hd.1,hd.2]
  have hB : 0 < 2 + (tailFactor b)^2 := by positivity
  obtain ⟨ε,hε,hs⟩ := small_gain hB hη
  let δ := ε / 8
  have hδ : 0 < δ := by unfold δ; positivity
  let L := (tailFactor b)^2 / δ
  have hL : 0 < L := by unfold L; have := tailFactor_pos hb; positivity
  obtain ⟨K,hK,ht⟩ := HSE.tight_density hf E (show 0 < 4*δ/L by positivity)
  obtain ⟨D,hD,hh⟩ := hs (K*L/δ) (by positivity)
  refine ⟨b,⟨hb,hba⟩,D,hD,?_⟩
  intro T C' a' u hu h₀ t ht' n M hM v
  obtain ⟨_,_,hg⟩ := hu.curve
  have h₁ := finite_base (hu.kinetic t ht') (hu.slice t)
  have h₂ := finite_loaded n hb.le (hg.bounds t ht') (hu.slice t)
  have hi : Moment (4*b) (u t) := by
    rw [show 4*b = d by unfold b; ring]
    exact hm C' a' T u hu h₀ t ht'
  apply hh _ M h₂ hM (line_bound hb h₁ (hu.kinetic t ht').mass hi h₂) _ v
  exact (tail_bound hb hδ rfl h₁ h₂ hi (ht T C' a' u hu h₀ t ht')).trans_eq
    (show 8*δ = ε by unfold δ; ring)

end FengWangKac.Boltzmann.HSU
