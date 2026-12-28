import FengWangKac.BoltzmannSpreadContact
import FengWangKac.BoltzmannPacketBeltMass

/-! # An angular interval with gain proportional to its width -/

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

def zone (η : ℝ) := Ioc (π/2-η) (π/2)

def angularDensity (l ν : ℝ) := l*(π/2)^(-1-ν)

theorem angularDensity_pos (hl : 0 < l) (ν : ℝ) : 0 < angularDensity l ν := by
  unfold angularDensity
  positivity

theorem zone_angles (he : η ≤ 1/4) (hs : s ∈ zone η) : π/3 ≤ s ∧ FoldAngle s := by
  have h : π/3 ≤ s := by linarith only [hs.1,he,Real.two_le_pi]
  exact ⟨h,(by positivity : 0 < π/3).trans_le h,hs.2⟩

theorem zone_measure (hb : PowerAngles b β ν₀ (π/2) l D) (hη : 0 < η) (he : η ≤ 1/4) :
    angleMeasure b (zone η) ≠ ⊤ ∧
      angularDensity l ν₀ * η ≤ (angleMeasure b).real (zone η) := by
  have hh : zone η ⊆ Icc (π/3) (π/2) := fun _ hs => ⟨(zone_angles he hs).1,hs.2⟩
  have h := Packets.rays_bounds hb pole (by positivity) measurableSet_Ioc hh
  rw [Packets.rays_marginal b pole measurableSet_Ioc,Real.volume_Ioc,sub_sub_cancel] at h
  have ht : angleMeasure b (zone η) ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h.2
  have hl := ENNReal.toReal_mono ht h.1
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (show 0 ≤ l*(π/2)^(-1-ν₀) from (angularDensity_pos hb.lower_pos ν₀).le),
    ENNReal.toReal_ofReal hη.le] at hl
  exact ⟨ht,hl⟩

def basePrice (b : Angular) (B : ℝ) := 4*moment B*b.betaTwo

theorem basePrice_nonneg (b : Angular) (hB : 0 ≤ B) : 0 ≤ basePrice b B :=
  mul_nonneg (mul_nonneg (by norm_num) (moment_nonneg hB)) b.second_pos.le

def Gain (γ : ℝ) (f : Velocity → ℝ) (v : Velocity) (d η r : ℝ) :=
  ∀ s ∈ zone η, r ≤ ∫ x, retainedGain f v d s x ∂spinLaw γ

theorem Touch.angle (h : Touch f v d) (hf : Background f L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hg : Gain γ f v d η r) (hs : FoldAngle s) :
    (zone η).indicator (fun _ => r/2) s - 8*d*moment B*sin s^2 ≤ Decay.angularDrift γ f v s := by
  refine le_trans (sub_le_sub ?_ le_rfl) (h.drift hf hγ hB hs)
  by_cases he : s ∈ zone η
  · rw [indicator_of_mem he]
    exact div_le_div_of_nonneg_right (hg s he) zero_le_two
  rw [indicator_of_notMem he]
  exact div_nonneg (integral_nonneg (retained_nonneg hf v d s)) zero_le_two

end Spread

end FengWangKac.Boltzmann
