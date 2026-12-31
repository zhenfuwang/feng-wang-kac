import FengWangKac.BoltzmannHSUabPolynomial

/-! # Dual bounds for differentiated pair entropy -/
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
variable {y z q a₁ a₂ a₃ a₄ P E U₀ : ℝ}

def jumpAt (ψ : Velocity → ℝ) (x : Event) :=
  ψ (after x).1 + ψ (after x).2 - (ψ (before x).1 + ψ (before x).2)

def charge (f g : Velocity → ℝ) (x : Event) :=
  |jumpAt (logDensity f) x| * amplitude f (before x).1 * f (before x).2 * g (before x).1

theorem jump_meas (h : Measurable ψ) : Measurable (jumpAt ψ) := by
  have ha : Measurable after := by
    rw [show after = before ∘ reversal from funext fun x => (before_reverse x).symm]
    exact measurable_fst.comp reversal.measurable
  exact ((h.comp ha.fst).add (h.comp ha.snd)).sub
    ((h.comp measurable_fst.fst).add (h.comp measurable_fst.snd))

theorem charge_meas (hf : Measurable f) (hg : Measurable g) : Measurable (charge f g) := by
  have ha : Measurable (amplitude f) := Real.continuous_sqrt.measurable.comp hf
  exact ((((jump_meas hf.log).abs.mul (ha.comp measurable_fst.fst)).mul
    (hf.comp measurable_fst.snd)).mul (hg.comp measurable_fst.fst))

theorem charge_nonneg (hf : PositiveDensity f) (hg : ∀ v, 0 ≤ g v) (x : Event) :
    0 ≤ charge f g x :=
  mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (root_nonneg _ _)) (hf.pos _).le) (hg _)

theorem rootPair_log (hf : PositiveDensity f) (p : Pair) :
    (2:ℝ) * log (rootPair f p) = logDensity f p.1 + logDensity f p.2 := by
  have hh := Real.log_pow (rootPair f p) 2
  rw [rootPair_sq hf,Real.log_mul (hf.pos _).ne' (hf.pos _).ne'] at hh
  simpa only [Nat.cast_ofNat] using hh.symm

theorem charge_eq (hf : PositiveDensity f) (g : Velocity → ℝ) (x : Event) :
    charge f g x = (2*rootPair f (before x)) *
      |log (rootPair f (after x)) - log (rootPair f (before x))| *
        (g (before x).1 * amplitude f (before x).2) := by
  unfold charge jumpAt
  rw [← rootPair_log hf,← rootPair_log hf,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold rootPair
  conv_lhs => rw [← root_sq hf (before x).2]
  ring

def floorCost (c A : ℝ) := 1 + |log c| + A

def Floor (f : Velocity → ℝ) (K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ p, -log (rootPair f p) ≤ K * (1 + energy p)

theorem floor_estimate (hf : PositiveDensity f) (hc : 0 < c) (hA : 0 < A)
    (h : ∀ v, bell c A v ≤ f v) : Floor f (floorCost c A) := by
  have hlog (v : Velocity) : log c - A*‖v‖^2 ≤ logDensity f v := by
    have hh := Real.log_le_log (mul_pos hc (exp_pos _)) (h v)
    rw [Real.log_mul hc.ne' (exp_pos _).ne',Real.log_exp] at hh
    unfold logDensity
    linarith
  unfold floorCost
  refine ⟨by linarith [abs_nonneg (log c)],fun p => ?_⟩
  unfold energy
  linarith only [hlog p.1,hlog p.2,rootPair_log hf p,neg_le_abs (log c),
    show 0 ≤ (2 + 2 * |log c| + A) * (‖p.1‖^2 + ‖p.2‖^2) by positivity,hA]

theorem rootPair_pos (hf : PositiveDensity f) (p : Pair) : 0 < rootPair f p :=
  mul_pos (Real.sqrt_pos.mpr (hf.pos _)) (Real.sqrt_pos.mpr (hf.pos _))

def multiplier (K : ℝ) (m : ℕ) := 4*(K+m+1)

theorem multiplier_pos (hK : 1 ≤ K) (m : ℕ) : 0 < multiplier K m := by
  have : 0 < K := by linarith
  unfold multiplier
  positivity

theorem charge_le (hf : PositiveDensity f) (hk : Floor f K) (hn : ∀ v, 0 ≤ g v)
    (hm : 0 < m) (x : Event) (hr : 0 < speed (before x)) (hs : 0 < s) :
    charge f g x ≤ multiplier K m * s ^ power m * (speed (before x) ^ (power m - 1) *
      |difference (amplitude f) x| * (g (before x).1 * amplitude f (before x).2) / s +
      speed (before x) ^ (power m - 1) * travel m f g (before x)) := by
  have hl := hk.2 (after x)
  rw [after,energy_outgoing] at hl
  have hP : 1 ≤ 1 + energy (before x) := le_add_of_nonneg_right (by unfold energy; positivity)
  have hd := mul_nonneg (hn (before x).1) (root_nonneg f (before x).2)
  rw [charge_eq hf]
  refine (mixed_log hm (mul_pos hr hs) (rootPair_pos hf (before x))
    (rootPair_pos hf (after x)) hP hk.1 hl hd).trans ?_
  have hp := multiplier_pos hk.1 m
  have hw := Real.rpow_pos_of_pos hr (power m - 1)
  rw [Real.mul_rpow hr.le hs.le,show speed (before x)^power m =
    speed (before x)^(power m - 1)*speed (before x) by
      rw [Real.rpow_sub_one hr.ne']; field_simp]
  change multiplier K m * (_ * _) * _ ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (travel_bound hf m g (before x)) hw.le))
      (mul_nonneg hp.le (Real.rpow_nonneg hs.le _)))
  change _ ≤ _ * (speed (before x) ^ (power m - 1) *
    |rootPair f (after x) - rootPair f (before x)| * _ / s + _)
  unfold degree
  apply le_of_eq
  field_simp

def jumpCost (K γ B I M : ℝ) (m : ℕ) :=
  multiplier K m * (scaleCost γ B m * (1 + I/2) + scaleCost γ B m * travelCost m B M)

theorem charge_spin (hf : LogSlice f c C a A L) (hk : Floor f K) (hγ : VerySoft γ)
    (hκ : κ ∈ Icc γ (-2)) (hm : -2 - γ < power m) (h₀ : 0 < m)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I)
    (hM : Relaxation.moment (2*degree m) f ≤ M)
    (hg : Measurable g) (hG : Expected volume (fun v => g v^2) 1)
    (hn : ∀ v, 0 ≤ g v) (hs : 0 < s) :
    Expected ((spinLaw κ).prod volume)
      (fun z => charge f g (eventAt z.2 s z.1)) (jumpCost K γ B I M m * s^power m) := by
  have h₁ := scale_effort hf hγ hκ hm hB hi hg hG hn hs
  have h₂ := scale_travel hf hγ hκ hm hB hM hg hG
  have hp := mul_nonneg (multiplier_pos hk.1 m).le (Real.rpow_nonneg hs.le (power m))
  refine (((h₁.add h₂).scale hp).trans (by unfold jumpCost; exact le_of_eq (by ring))).mono_ae
    ((charge_meas hf.continuous.measurable hg).comp
      (sample_measurable.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)))
    (ae_of_all _ (fun z => charge_nonneg hf.density hn _)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos κ)] with z hz
  have he : before (eventAt z.2 s z.1) = orbit 0 z := by
    simp only [orbit_zero,eventAt,before,Decay.fixFirst,draw_partner]
  have hr : 0 < speed (before (eventAt z.2 s z.1)) := by
    rw [he,orbit_speed]
    exact abs_pos.mpr hz.ne'
  have hh := charge_le hf.density hk hn h₀ _ hr hs
  rw [he,orbit_speed,difference_eq _ _ _ hz,← orbitChange_eq] at hh
  refine hh.trans_eq ?_
  simp only [orbit_zero,angularEffort,orbitChange,rootPair,product,factorAt]
  ring

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
