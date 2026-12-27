import FengWangKac.BoltzmannHighEnergy

/-! # A pointwise, integrable bound for the full entropy density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
local notation "Eₙ" => FengWangKac.energy

def logCost (c C A : ℝ) := |log C - log c| + A

theorem TwoGaussians.logCost_pos (h : TwoGaussians f c C a A) : 0 < logCost c C A :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) h.exponent

theorem TwoGaussians.tensor (h : TwoGaussians f c C a A) (V : Configuration n) :
    tensorDensity f V ∈ Icc (profile c A V) (profile C a V) := by
  simp only [mem_Icc,profile,tensorDensity]
  exact ⟨Finset.prod_le_prod (fun i _ => mul_nonneg h.lower_pos.le (exp_pos _).le)
    (fun i _ => h.lower (V i)),Finset.prod_le_prod (fun i _ => (h.pos (V i)).le)
      (fun i _ => h.upper (V i))⟩

theorem TwoGaussians.profile_log (h : TwoGaussians f c C a A) (V : Configuration n) :
    log (profile C a V) - log (tensorDensity f V) ≤ logCost c C A * Eₙ V := by
  have hp : 0 < profile c A V := by
    rw [profile_eq]
    exact mul_pos (pow_pos h.lower_pos _) (exp_pos _)
  apply (sub_le_sub_left (log_le_log hp (h.tensor V).1) _).trans
  rw [profile_eq,profile_eq,log_mul (pow_pos h.upper_pos _).ne' (exp_pos _).ne',
    log_mul (pow_pos h.lower_pos _).ne' (exp_pos _).ne',log_exp,log_exp,log_pow,log_pow,
    energy_eq_momentumEnergy,logCost]
  have he : 0 ≤ (momentumEnergy V).2 := totalKinetic_nonneg V
  have hn := Nat.cast_nonneg (α := ℝ) n
  linarith only [mul_le_mul_of_nonneg_left (le_abs_self (log C - log c)) hn,
    mul_nonneg h.decay.le he,mul_nonneg h.exponent.le hn,mul_nonneg (abs_nonneg (log C-log c)) he]

def entropyEnvelope (c C a A : ℝ) (V : Configuration n) :=
  logCost c C A * (Eₙ V * profile C a V) + profile C a V

theorem TwoGaussians.envelope (h : TwoGaussians f c C a A) {V : Configuration n}
    (hb : F V ∈ Icc 0 (profile C a V)) :
    ‖entropyDensity F (tensorDensity f) V‖ ≤ entropyEnvelope c C a A V := by
  have hp := tensorDensity_pos h.pos V
  have he := (Nat.cast_nonneg n).trans (energy_ge_count V)
  have hn := mul_nonneg h.logCost_pos.le (mul_nonneg he (hb.1.trans hb.2))
  rw [Real.norm_eq_abs,entropyDensity,entropyEnvelope,abs_le]
  constructor
  · have hl := ell_nonneg hb.1 hp
    unfold ell at hl
    linarith only [hl,hb.1,hn,(h.tensor V).2]
  rcases hb.1.eq_or_lt with hz|hz
  · rw [← hz,zero_mul]
    exact add_nonneg hn (hb.1.trans hb.2)
  rw [log_div hz.ne' hp.ne']
  have hlog := log_le_log hz hb.2
  have hb' : log (F V) - log (tensorDensity f V) ≤ logCost c C A * Eₙ V := by
    linarith only [hlog,h.profile_log V]
  refine (mul_le_mul_of_nonneg_left hb' hz.le).trans ?_
  rw [mul_comm (F V),← mul_assoc (logCost c C A)]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hb.2 (mul_nonneg h.logCost_pos.le he))
    (hz.le.trans hb.2)

theorem TwoGaussians.envelope_integrable (h : TwoGaussians f c C a A) :
    Integrable (entropyEnvelope (n := n) c C a A) :=
  ((profile_energy h.upper_pos h.decay).const_mul _).add (profile_integrable C h.decay)

theorem ParticleLaw.entropy_pair {g : Velocity → ℝ} (hF : ParticleLaw g C a F)
    (hf : PositiveDensity f) (h : TwoGaussians f c C a A) :
    EntropyPair F (tensorDensity f) := by
  have hm := hF.integrable.aemeasurable
  have hi := (tensorDensity_integrable (N := n) hf.integrable).aemeasurable
  exact ⟨hF.bounds.mono fun _ hb => hb.1,ae_of_all _ (tensorDensity_pos hf.pos),
    hF.mass,tensorDensity_mass_one hf.mass,h.envelope_integrable.mono'
      (hm.mul (hm.div hi).log).aestronglyMeasurable (hF.bounds.mono fun _ hb => h.envelope hb)⟩

end FengWangKac.Boltzmann
