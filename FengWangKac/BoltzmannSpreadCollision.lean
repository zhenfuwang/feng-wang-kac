import FengWangKac.BoltzmannSpreadFrame

/-! # A lower bound for the full noncutoff collision term at a contact -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Spread
open LongTime Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {z y : Velocity} {U : Frame} {X₀ : Spin} {κ η d₀ ρ : ℝ} {j₀ k₀ : ℕ}

theorem background (h : LogSlice f c C a A L) : Background f C := by
  have hf := h.density
  refine ⟨h.continuous,fun _ => (hf.pos _).le,fun v => (h.bounds.upper v).trans ?_,
    ⟨hf.integrable,hf.mass.le⟩⟩
  exact mul_le_of_le_one_right h.bounds.upper_pos.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr h.bounds.decay.le) (sq_nonneg _)))

theorem cubic_nonneg (hf : Background f L) (hB : Expected volume (fun v => f v^3) B) :
    0 ≤ B :=
  (integral_nonneg fun v => pow_nonneg (hf.nonneg v) 3).trans hB.le

theorem Touch.collision_zone (h : Touch f v d) (hf : LogSlice f c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ)
    (hB : Expected volume (fun y => f y^3) B)
    (hz : angleMeasure b (zone η) ≠ ⊤ ∧ angularDensity l ν₀ * η ≤ (angleMeasure b).real (zone η))
    (hr : 0 ≤ r) (hg : Gain γ f v d η r) :
    angularDensity l ν₀ * η * r / 4 - basePrice b B*d ≤ softQ b γ f v := by
  have hd := (hf.density.pos v).le.trans h.value
  have hm := moment_nonneg (cubic_nonneg (background hf) hB)
  obtain ⟨hi,hq⟩ := log_frame hf hb hγ v
  obtain ⟨hfin,hs⟩ := hz
  have hx := angleMeasure_expected b
  have hu := (integrableOn_const (C := r/2) hfin).integrable_indicator
    (show MeasurableSet (zone η) from measurableSet_Ioc)
  have ha := integral_mono_ae (hu.sub' (hx.integrable.const_mul (8*d*moment B))) hi
    ((angleMeasure_range hb).mono fun s hs => h.angle (background hf) hγ hB hg hs)
  rw [integral_sub hu (hx.integrable.const_mul _),integral_const_mul,
    integral_indicator (show MeasurableSet (zone η) from measurableSet_Ioc),setIntegral_const,
    smul_eq_mul] at ha
  rw [hq,basePrice]
  linarith only [ha,mul_le_mul_of_nonneg_left hx.le (by positivity : 0 ≤ 8*d*moment B),
    mul_le_mul_of_nonneg_right hs hr]

theorem Touch.collision (h : Touch f v d) (hf : LogSlice f c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hB : Expected volume (fun y => f y^3) B) (hη : 0 < η) (he : η ≤ 1/4)
    (hr : 0 ≤ r) (hg : Gain γ f v d η r) :
    angularDensity l ν₀ * η * r / 4 - basePrice b B*d ≤ softQ b γ f v :=
  h.collision_zone hf hb.folded hγ hB (zone_measure hb hη he) hr hg

end Spread

end FengWangKac.Boltzmann
