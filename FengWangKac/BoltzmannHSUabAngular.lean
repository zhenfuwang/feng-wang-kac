import FengWangKac.BoltzmannHSUabJump
import FengWangKac.BoltzmannHSEpScheme

/-! # Uniform logarithmic charge for the entire angular approximation -/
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

theorem choose_power (hγ : VerySoft γ) (hν : ν₀ < 1) :
    ∃ m : ℕ, 0 < m ∧ -2 - γ < power m ∧ ν₀ < power m := by
  have hx : max 0 (max (-2-γ) ν₀) < 1 := by
    exact max_lt zero_lt_one (max_lt (by linarith [hγ.1]) hν)
  obtain ⟨m,h⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
  have hm : max 0 (max (-2-γ) ν₀) < power m := by unfold power; linarith
  refine ⟨m,?_,max_lt_iff.mp (max_lt_iff.mp hm).2⟩
  exact Nat.pos_of_ne_zero fun h₀ => by simpa [power,h₀] using (max_lt_iff.mp hm).1

theorem angular_control (S : Scheme b γ f) :
    ∃ m : ℕ, 0 < m ∧ -2 - γ < power m ∧ ∃ J > (0:ℝ), ∀ n : ℕ,
      Expected (angleMeasure (S.law n)) (fun s => s ^ power m) J := by
  obtain ⟨_,ν,_,_,hb,hν⟩ := S.angular 0
  obtain ⟨m,hm,hγ,he⟩ := choose_power S.soft hν
  have hi := hb.moment he
  rw [(S.adds 0).angle (S.range 0).1.le,integrable_add_measure,
    integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (S.range 0).1)
      ENNReal.ofReal_ne_top] at hi
  let A (b : Angular) := ∫ s, s ^ power m ∂angleMeasure b
  refine ⟨m,hm,hγ,1 + |A b| + |A S.extra|,by positivity,fun n => ?_⟩
  rw [(S.adds n).angle (S.range n).1.le]
  have hn := hi.2.smul_measure (c := ENNReal.ofReal (S.coefficient n)) ENNReal.ofReal_ne_top
  refine ⟨integrable_add_measure.mpr ⟨hi.1,hn⟩,?_⟩
  rw [integral_add_measure hi.1 hn,integral_smul_measure,ENNReal.toReal_ofReal (S.range n).1.le,
    smul_eq_mul]
  exact add_le_add ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
    ((mul_le_mul_of_nonneg_left (le_abs_self _) (S.range n).1.le).trans
      (mul_le_of_le_one_left (abs_nonneg _) (S.range n).2))

theorem sample_power {P : Event → ℝ} (hb : b.Folded)
    (hμ : Expected (angleMeasure b) (fun s => s ^ power m) J) (hJ : 0 < J) (hK : 0 < K)
    (hm : Measurable P) (hn : ∀ x, 0 ≤ P x)
    (h : ∀ s, FoldAngle s → Expected ((spinLaw γ).prod volume)
      (fun z => P (eventAt z.2 s z.1)) (K * s ^ power m)) :
    Expected (full b γ).law P (K * J) := by
  refine expected_extended hm hn (mul_pos hK hJ).le ?_
  have hq : 0 ≤ᵐ[angleMeasure b] fun s => K*s^power m :=
    (angleMeasure_range hb).mono fun _ hs => mul_nonneg hK.le (Real.rpow_nonneg hs.1.le _)
  have hh := hμ.scale hK.le
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hh.le)
  rw [law_spin _ _ hm.ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal hh.integrable hq]
  apply lintegral_mono_ae
  filter_upwards [angleMeasure_range hb] with s hs
  exact extended_expected (fun _ => hn _) (h s hs)

structure Envelope (f : Velocity → ℝ) (K B I M : ℝ) (m : ℕ) : Prop where
  floor : Floor f K
  cubic : Expected volume (fun v => f v^3) B
  fisher : information f ≤ I
  moment : Relaxation.moment (2*degree m) f ≤ M

def ChargeBound (W : Rate) (f : Velocity → ℝ) (R : ℝ) :=
  ∀ g : Velocity → ℝ, Measurable g → Expected volume (fun v => g v^2) 1 →
    (∀ v, 0 ≤ g v) → Expected W.law (charge f g) R

theorem charge_expected (hf : LogSlice f c C a A L) (h : Envelope f K B I M m)
    (hb : b.Folded) (hγ : VerySoft γ) (hκ : κ ∈ Icc γ (-2))
    (hm : -2 - γ < power m) (h₀ : 0 < m)
    (hμ : Expected (angleMeasure b) (fun s => s ^ power m) J) (hJ : 0 < J) :
    ChargeBound (full b κ) f ((1 + |jumpCost K γ B I M m|) * J) := by
  intro g hg hG hn
  refine sample_power hb hμ hJ (by positivity)
    (charge_meas hf.continuous.measurable hg) (charge_nonneg hf.density hn) (fun s hs => ?_)
  exact (charge_spin hf h.floor hγ hκ hm h₀ h.cubic h.fisher h.moment hg hG hn hs.1).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
      (Real.rpow_nonneg hs.1.le _))

theorem scheme_charge (S : Scheme b γ f) :
    ∃ m : ℕ, ∀ K B I M : ℝ, ∃ R > (0:ℝ), ∀ n : ℕ, ∀ ⦃g c C a A L⦄, LogSlice g c C a A L →
      Envelope g K B I M m → ChargeBound (full (S.law n) (exponent γ n)) g R := by
  obtain ⟨m,h₀,hm,J,hJ,hμ⟩ := angular_control S
  refine ⟨m,fun K B I M => ⟨(1 + |jumpCost K γ B I M m|) * J,by positivity,
    fun n g c C a A L hg h => ?_⟩⟩
  exact charge_expected hg h (S.first_law n).folded S.soft
    (Ioc_subset_Icc_self (exponent_range S.below n)) hm h₀ (hμ n) hJ

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
