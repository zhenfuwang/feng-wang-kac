import FengWangKac.BoltzmannStaticDensity
import FengWangKac.BoltzmannSectorProduction

/-! # Finite production and bounded total entropy of the two-hit density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Static
open JointEntropyPair Sharp Sharp.Rosenthal Sums Matching

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R α r s t d δ ε : ℝ}
variable {f g : Velocity → ℝ} {μ : Measure Velocity} {H P Q : Set Velocity}
variable {V : Configuration n} {S U : Set (Configuration n)} {F G : Configuration n → ℝ}
variable {p : Pair} {E : Set Pair} {J : Pair → ℝ} {σ : Direction} {x : Attempt n}

structure TiltLaw (K : ℝ) (H : Set Velocity) (f : Velocity → ℝ) (n : ℕ) : Prop where
  normalizer : mass K H f n ∈ Icc (1/2:ℝ) 2
  entropy : EntropyPair (density K H f : Configuration n → ℝ) (tensorDensity f)
  finite : ∀ {W : Rate} {L : ℝ}, W.pair.Bounded L → ∀ k : Fin n,
    FiniteProduction W (density K H f) f k

theorem density_band (hh : MeasurableSet H) (hf : PositiveDensity f)
    (hz : 0 < mass K H f n) (hs : Sector (lowEnergy K n) R)
    (hl : ∀ v, ‖v‖ ≤ R → |log (f v)| ≤ B) (hb : 0 ≤ B) :
    ∃ d M, Band volume (lowEnergy K n) d M (density K H f) := by
  have hi := inv_pos.mpr hz
  have hn : 0 ≤ (n:ℝ)*B := by positivity
  have he : exp (-(n*B)) ≤ 2*exp (n*B) :=
    (exp_le_exp.mpr (neg_le_self hn)).trans (le_mul_of_one_le_left (exp_pos _).le (by norm_num))
  refine ⟨_,_,mul_pos hi (exp_pos (-(n*B))),mul_le_mul_of_nonneg_left he hi.le,
    ((weight_int hh hf K n).const_mul _).aestronglyMeasurable,?_⟩
  filter_upwards with V
  refine ⟨fun hv => ?_,fun hv => density_out hv _ _⟩
  have ht := tensor_floor hs hf hl hv
  have hp := (tensorDensity_pos hf.pos V).le
  rw [density,weight,indicator_of_mem hv]
  exact ⟨mul_le_mul_of_nonneg_left (ht.1.trans (le_mul_of_one_le_left hp
    (boost_bounds H V).1)) hi.le,mul_le_mul_of_nonneg_left
    (mul_le_mul (boost_bounds H V).2 ht.2 hp (by norm_num)) hi.le⟩

theorem tilt_law (hh : MeasurableSet H) (hf : LogSlice f c C a A B) (hn : 2 ≤ n) :
    TiltLaw (tailLevel C a) H f n := by
  have hz := mass_bounds hh hf.density hf.datum hn
  have hp : 0 < mass (tailLevel C a) H f n := lt_of_lt_of_le (by norm_num) hz.1
  let R := √(tailLevel C a*n)
  have hs := lowEnergy_sector (tailLevel C a) n
  let M := max |log (gaussianFloor c A R)| |log C|
  have hl : ∀ v, ‖v‖ ≤ R → |log (f v)| ≤ M := fun v hv =>
    log_bound (hf.bounds.floor_pos R) ⟨hf.bounds.local_floor hv,hf.bounds.upper_const v⟩
  obtain ⟨_,_,hd⟩ := density_band hh hf.density hp hs hl ((abs_nonneg _).trans (le_max_left _ _))
  exact ⟨hz,hs.entropy_pair hf.density hf.bounds hd (density_mass hp),
    fun hw k => hs.finite_production hw hf.density hl hd k⟩

theorem TiltLaw.pos (h : TiltLaw K H f n) : 0 < mass K H f n :=
  lt_of_lt_of_le (by norm_num) h.normalizer.1

theorem TiltLaw.total (h : TiltLaw K H f n) (hf : PositiveDensity f) :
    (∫ V : Configuration n, entropyDensity (density K H f) (tensorDensity f) V) ≤ log 4 := by
  refine (integral_mono h.entropy.integrable (h.entropy.integrable_left.mul_const (log 4)) ?_).trans_eq ?_
  · intro V
    change density K H f V * log (likelihood (density K H f) (tensorDensity f) V) ≤ _
    rw [density_ratio hf]
    refine mul_le_mul_of_nonneg_left ?_ (density_nonneg hf h.pos V)
    by_cases hv : V ∈ lowEnergy K n
    · have hb : 0 < weight K H V := by
        rw [weight,indicator_of_mem hv]; exact zero_lt_one.trans_le (boost_bounds H V).1
      refine Real.log_le_log (mul_pos (inv_pos.mpr h.pos) hb) ?_
      rw [inv_mul_le_iff₀ h.pos]
      linarith [(weight_bounds K H V).2,h.normalizer.1]
    rw [weight,indicator_of_notMem hv,mul_zero,Real.log_zero]
    exact Real.log_nonneg (by norm_num)
  rw [integral_mul_const,h.entropy.mass,one_mul]

end Packets.Static

end FengWangKac.Boltzmann
