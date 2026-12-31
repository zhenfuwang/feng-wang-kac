import FengWangKac.BoltzmannHSUagHellinger

/-! # Uniform logarithmic charge on every compact interval of a viscosity solution -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
variable {y z y₀ z₀ a₁ a₂ a₃ a₄ P E U₀ c₀ C₀ a₀ A₀ L₀ : ℝ}
variable {q h j₀ : Velocity → ℝ}



variable {H J₁ U₁ V₁ Y Z₁ Y₀ Z₀ d₁ Φ Ψ : ℝ → ℝ} {r₀ : ℝ}

open Appendix.Regularized
variable {P₀ P₁ : Event → ℝ} {P₂ : Velocity → Prop} {seq : ℕ → Velocity → ℝ}

theorem all_velocities (W : Rate) (hp : ∀ᵐ v ∂volume, P₂ v) :
    ∀ᵐ x ∂W.law, (P₂ (before x).1 ∧ P₂ (before x).2) ∧
      P₂ (after x).1 ∧ P₂ (after x).2 := by
  have hh := StrongLimit.first_ae W hp
  have he : ∀ᵐ x ∂W.law, P₂ (before x).1 ∧ P₂ (before x).2 := by
    filter_upwards [hh,W.exchange_preserving.quasiMeasurePreserving.ae hh] with x hx hx'
    exact ⟨hx,hx'⟩
  filter_upwards [he,W.reverse_preserving.quasiMeasurePreserving.ae he] with x hx hy
  rw [before_reverse] at hy
  exact ⟨hx,hy⟩

theorem charge_converges (W : Rate) (hc : ∀ᵐ v ∂volume, Tendsto (fun n => seq n v)
    atTop (𝓝 (f v))) (hp : ∀ᵐ v ∂volume, 0 < f v) (g : Velocity → ℝ) :
    ∀ᵐ x ∂W.law, Tendsto (fun n => charge (seq n) g x) atTop (𝓝 (charge f g x)) := by
  filter_upwards [all_velocities W hc,all_velocities W hp] with x hx hy
  have hd : Tendsto (fun n => jumpAt (logDensity (seq n)) x) atTop
      (𝓝 (jumpAt (logDensity f) x)) :=
    ((hx.2.1.log hy.2.1.ne').add (hx.2.2.log hy.2.2.ne')).sub
      ((hx.1.1.log hy.1.1.ne').add (hx.1.2.log hy.1.2.ne'))
  exact ((hd.abs.mul hx.1.1.sqrt).mul hx.1.2).mul_const _

theorem limit_charge (S : Scheme b γ f) (hT : 0 ≤ T) :
    ∃ R > (0:ℝ), ∀ ⦃φ u⦄, S.Limit φ u → ∀ t ∈ Icc 0 T,
      ChargeBound (full b γ) (u t) R := by
  obtain ⟨_,ν,_,_,hb,hν⟩ := S.angular 0
  obtain ⟨m,h₀,hm,he⟩ := choose_power S.soft hν
  have hi := hb.moment he
  rw [(S.adds 0).angle (S.range 0).1.le,integrable_add_measure] at hi
  let J := 1 + |∫ s, s ^ power m ∂angleMeasure b|
  have hJ : 0 < J := by unfold J; positivity
  have hμ : Expected (angleMeasure b) (fun s => s ^ power m) J :=
    ⟨hi.1,(le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)⟩
  obtain ⟨c,hc,A,hA,hL⟩ := Partial.scheme_floor S hT
  obtain ⟨M,_,hM⟩ := S.moments (2*degree m)
  let R := (1+|jumpCost (floorCost c A) γ (cubicCap f) (information f) M m|) * J
  refine ⟨R,by unfold R; positivity,fun φ u h t ht g hg hG hn => ?_⟩
  have hd (n) : ChargeBound (full b γ) (S.path n t) R := by
    obtain ⟨_,_,_,_,_,hf⟩ := S.slice n ht.1
    exact charge_expected hf ⟨floor_estimate hf.density hc hA (hL n t ht),S.cubic n ht.1,
      S.information n ht.1,hM n t ht.1⟩ S.base.folded S.soft
      ⟨le_rfl,S.soft.2⟩ hm h₀ hμ hJ
  exact expected_limit (fun n => hd (φ n) g hg hG hn)
    (fun n => charge_nonneg (S.positive (φ n) ht.1) hn)
    (charge_converges _ (h.pointwise t ht.1) (StrongLimit.positive h ht.1) _)

def rowEnergy (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  rateSquare (flux b γ f) f

theorem rowEnergy_nonneg (hf : Density f) (b : Angular) (γ : ℝ) :
    0 ≤ rowEnergy b γ f := integral_nonneg fun v => div_nonneg (sq_nonneg _) (hf.nonneg v)

theorem testRate_nn (q h : Velocity → ℝ) (v : Velocity) : 0 ≤ testRate q h v :=
  div_nonneg (div_nonneg (norm_nonneg _) (root_nonneg _ _)) (Real.sqrt_nonneg _)

theorem testRate_meas (hq : Measurable q) (hf : Measurable f) : Measurable (testRate q f) :=
  (hq.norm.div (Real.continuous_sqrt.measurable.comp hf)).div_const _

theorem testRate_expected (hf : Density f) (hi : Integrable (rateChange q f)) :
    Expected volume (fun v => testRate q f v ^ 2) 1 := by
  have hp : 0 < 1 + rateSquare q f := add_pos_of_pos_of_nonneg zero_lt_one
    (integral_nonneg fun v => div_nonneg (sq_nonneg _) (hf.nonneg v))
  have he (v : Velocity) : testRate q f v ^ 2 = (1 + rateSquare q f)⁻¹ * rateChange q f v := by
    rw [testRate,div_pow,div_pow,amplitude,Real.sq_sqrt (hf.nonneg _),Real.sq_sqrt hp.le,
      Real.norm_eq_abs,sq_abs,div_eq_inv_mul,rateChange]
  simp only [he]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,← div_eq_inv_mul,div_le_iff₀ hp,one_mul]
  exact le_add_of_nonneg_left zero_le_one

def driftTerm (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  driver f (flux b γ f) f

def productTerm (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (x : Event) :=
  score b γ f (before x).1 * difference f x

theorem drift_control (H : S.Limit φ u) (ht : 0 ≤ t)
    (hi : Integrable (rateChange (flux b γ (u t)) (u t)))
    (hk : ChargeBound (full b γ) (u t) R) :
    Expected (full b γ).law (fun x => |driftTerm b γ (u t) x|)
      (√(1 + rowEnergy b γ (u t)) * R) := by
  have hf := H.density t ht
  have hq := flux_meas b γ hf.measurable
  have hg := testRate_meas hq hf.measurable
  have hh := rowEnergy_nonneg hf b γ
  have he := (hk _ hg (testRate_expected hf hi) (testRate_nn _ _)).scale
    (Real.sqrt_nonneg (1 + rowEnergy b γ (u t)))
  refine he.mono_ae (driver_meas hf.measurable hq hf.measurable).abs
    (ae_of_all _ fun _ => abs_nonneg _) ?_
  filter_upwards [StrongLimit.first_ae (full b γ) (StrongLimit.positive H ht)] with x hx
  have hp : 0 < amplitude (u t) (before x).1 := Real.sqrt_pos.mpr hx
  have hE : 0 < √(1+rowEnergy b γ (u t)) := by positivity
  rw [driftTerm,driver,abs_mul,abs_mul,abs_of_nonneg (hf.nonneg _),charge,testRate,
    Real.norm_eq_abs,← show rowEnergy b γ (u t) = rateSquare (flux b γ (u t)) (u t) from rfl]
  apply le_of_eq
  field_simp

theorem product_meas (b : Angular) (γ : ℝ) (hf : Measurable f) :
    Measurable (productTerm b γ f) :=
  (((flux_meas b γ hf).div hf).comp measurable_fst.fst).mul (difference_meas hf)

def scoreClip (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (n : ℕ) (v : Velocity) :=
  min |score b γ f v| n

theorem clip_le (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (n : ℕ) (v : Velocity) :
    0 ≤ scoreClip b γ f n v ∧ scoreClip b γ f n v ≤ |score b γ f v| :=
  ⟨le_min (abs_nonneg _) (by positivity),min_le_left _ _⟩

theorem clip_meas (b : Angular) (γ : ℝ) (hf : Measurable f) (n : ℕ) :
    Measurable (scoreClip b γ f n) :=
  ((flux_meas b γ hf).div hf).abs.min measurable_const

theorem clip_bound (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (n : ℕ) (v : Velocity) :
    ‖scoreClip b γ f n v‖ ≤ n := by
  rw [Real.norm_of_nonneg (clip_le _ _ _ _ _).1]
  exact min_le_right _ _

theorem clip_tendsto (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (v : Velocity) :
    Tendsto (fun n => scoreClip b γ f n v) atTop (𝓝 |score b γ f v|) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop |score b γ f v|)] with n hn
  exact (min_eq_left hn).symm

theorem clip_rate (hf : Density f) (b : Angular) (γ : ℝ) (n : ℕ) (v : Velocity) :
    scoreClip b γ f n v * flux b γ f v ≤ rateChange (flux b γ f) f v := by
  have hh := clip_le b γ f n v
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) hh.1).trans
    ((mul_le_mul_of_nonneg_right hh.2 (abs_nonneg _)).trans_eq ?_)
  rw [score,abs_div,abs_of_nonneg (hf.nonneg _),div_mul_eq_mul_div,← sq,sq_abs]
  rfl

theorem clip_price (hf : Density f) (b : Angular) (γ : ℝ) (n : ℕ) (v : Velocity) :
    amplitude f v * scoreClip b γ f n v ≤
      √(1+rowEnergy b γ f) * testRate (flux b γ f) f v := by
  refine (mul_le_mul_of_nonneg_left (clip_le _ _ _ _ _).2 (root_nonneg _ _)).trans_eq ?_
  have hE := rowEnergy_nonneg hf b γ
  have hp : 0 < √(1+rowEnergy b γ f) := by positivity
  rw [score,abs_div,abs_of_nonneg (hf.nonneg _),testRate,Real.norm_eq_abs,
    ← show rowEnergy b γ f = rateSquare (flux b γ f) f from rfl,mul_div_cancel₀ _ hp.ne']
  have he : amplitude f v ^ 2 = f v := Real.sq_sqrt (hf.nonneg v)
  by_cases h₀ : amplitude f v = 0
  · simp [h₀]
  rw [← he,sq,div_mul_eq_div_div,mul_div_cancel₀ _ h₀]

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
