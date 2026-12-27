import FengWangKac.BoltzmannCondition

/-! # Exhaustion by invariant energy sets in mass and in L² -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}
variable {i l : Fin n}
open scoped ENNReal
variable {R T t : ℝ} {u : ℝ → Velocity → ℝ} {S : Set (Configuration n)}
variable {x : State n} {d M : ℝ} {b : Angular}
variable {K : ℝ} {G : Configuration n → ℝ}
open scoped Topology

theorem retained_limit (hn : 2 ≤ n) (hi : Integrable F) :
    Tendsto (fun m : ℕ => retained (lowEnergy m n) F) atTop (𝓝 (∫ V, F V)) := by
  unfold retained
  refine tendsto_integral_of_dominated_convergence (fun V => ‖F V‖)
    (fun m => hi.1.indicator (lowEnergy_sector m n).measurable) hi.norm ?_ ?_
  · intro m
    filter_upwards with V
    by_cases h : V ∈ lowEnergy m n <;> simp [h]
  filter_upwards with V
  have h := tendsto_natCast_atTop_atTop.atTop_mul_const
    (show (0:ℝ) < n by exact_mod_cast (show 0 < n by omega))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.eventually (eventually_ge_atTop (FengWangKac.energy V))]
    with m hm using (indicator_of_mem (show V ∈ lowEnergy m n from hm) F).symm

def restrictEnergy (K : ℝ) (x : State n) : State n :=
  ((Lp.memLp x).indicator (lowEnergy_sector K n).measurable).toLp _

theorem restrictEnergy_ae (K : ℝ) (x : State n) :
    ⇑(restrictEnergy K x) =ᵐ[volume] (lowEnergy K n).indicator x :=
  ((Lp.memLp x).indicator (lowEnergy_sector K n).measurable).coeFn_toLp

theorem restrictEnergy_distance (K : ℝ) (x : State n) :
    ‖restrictEnergy K x - x‖^2 =
      (∫ V, x V^2) - retained (lowEnergy K n) (fun V => x V^2) := by
  have hi := (Lp.memLp x).integrable_sq
  rw [norm_square,retained,← integral_sub hi (hi.indicator (lowEnergy_sector K n).measurable)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (restrictEnergy K x) x,restrictEnergy_ae K x] with V hv hw
  rw [hv,Pi.sub_apply,hw]
  by_cases h : V ∈ lowEnergy K n <;> simp [h]

theorem restrictEnergy_limit (hn : 2 ≤ n) (x : State n) :
    Tendsto (fun m : ℕ => restrictEnergy m x) atTop (𝓝 x) := by
  have h := retained_limit hn (Lp.memLp x).integrable_sq
  have hh := (tendsto_const_nhds (x := (∫ V, x V^2))).sub h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [← restrictEnergy_distance,Real.sqrt_sq (norm_nonneg _),sub_self,sqrt_zero]
    using hh.sqrt

namespace GaussianDatum

def portion (hf : GaussianDatum f C a) (K : ℝ) (n : ℕ) : State n :=
  (retained (lowEnergy K n) (tensorDensity f))⁻¹ • restrictEnergy K (hf.initial n)

theorem portion_ae (hf : GaussianDatum f C a) (K : ℝ) (n : ℕ) :
    ⇑(hf.portion K n) =ᵐ[volume] conditioned (lowEnergy K n) (tensorDensity f) := by
  unfold portion
  filter_upwards [Lp.coeFn_smul (retained (lowEnergy K n) (tensorDensity f))⁻¹
    (restrictEnergy K (hf.initial n)),restrictEnergy_ae K (hf.initial n),
    hf.initial_ae n] with V hv hw hi
  rw [hv,Pi.smul_apply,smul_eq_mul,hw,conditioned]
  by_cases h : V ∈ lowEnergy K n <;> simp [h,hi]

theorem retained_one (hf : GaussianDatum f C a) (hn : 2 ≤ n) :
    Tendsto (fun m : ℕ => retained (lowEnergy m n) (tensorDensity f)) atTop (𝓝 1) := by
  simpa only [tensorDensity_mass_one hf.mass] using
    retained_limit hn (tensorDensity_integrable hf.integrable)

theorem portion_limit (hf : GaussianDatum f C a) (hn : 2 ≤ n) :
    Tendsto (fun m : ℕ => hf.portion m n) atTop (𝓝 (hf.initial n)) := by
  simpa only [inv_one,one_smul] using
    ((hf.retained_one hn).inv₀ one_ne_zero).smul (restrictEnergy_limit hn (hf.initial n))

end GaussianDatum
end FengWangKac.Boltzmann
