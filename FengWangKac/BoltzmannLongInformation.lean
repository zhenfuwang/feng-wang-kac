import FengWangKac.BoltzmannLongFisher

/-! # Finiteness of Fisher information on each slice and a uniform estimate from dissipation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

theorem amplitude_energy (hf : LogSlice f c C a A L) (v : Velocity) :
    energyDensity (amplitude f) v = f v * ‖fderiv ℝ (logDensity f) v‖^2 / 4 := by
  have he : amplitude f = fun z => exp ((1/2)*logDensity f z) := by
    ext z
    rw [amplitude,sqrt_eq_rpow,Real.rpow_def_of_pos (hf.density.pos z),mul_comm]
    rfl
  have hd := (((hf.logControl.diff v).hasFDerivAt).const_mul (1/2 : ℝ)).exp
  have hu := congrFun he v
  rw [energyDensity,he,hd.fderiv,norm_smul,← hu,norm_smul,mul_pow,
    amplitude_sq hf.density,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

theorem amplitude_energy_int (hf : LogSlice f c C a A L) :
    Integrable (energyDensity (amplitude f)) := by
  have hm := hf.density.integrable.add (energy_int hf.density hf.bounds)
  refine (hm.const_mul (L^2/4)).mono'
    (((amplitude_c1 hf).continuous_fderiv le_rfl).norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (show 0 ≤ energyDensity (amplitude f) v from sq_nonneg _),amplitude_energy hf,Pi.add_apply]
  have h := pow_le_pow_left₀ (norm_nonneg _) (hf.logControl.first v) 2
  rw [mul_pow,bracket,sq_sqrt (by positivity)] at h
  linarith only [mul_le_mul_of_nonneg_left h (hf.density.pos v).le]

def FisherMonotone (u : ℝ → Velocity → ℝ) :=
  AntitoneOn (fun t => ∫ v, energyDensity (amplitude (u t)) v) (Ici 1)

theorem FisherMonotone.bound (h : FisherMonotone u) (hu : Regular b γ u) :
    FisherBound u (∫ v, energyDensity (amplitude (u 1)) v) := by
  intro t ht
  obtain ⟨_,_,_,_,_,hf⟩ := hu.slice (zero_le_one.trans ht)
  exact ⟨amplitude_energy_int hf,h (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht⟩

theorem FisherMonotone.cubic (h : FisherMonotone u) (hu : Regular b γ u) :
    ∃ B, CubicBound u B :=
  ⟨_,(h.bound hu).cubic hu⟩

end LongTime

end FengWangKac.Boltzmann
