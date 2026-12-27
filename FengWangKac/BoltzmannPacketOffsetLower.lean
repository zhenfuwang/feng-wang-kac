import FengWangKac.BoltzmannPacketOffsetMass

/-! # A uniform fraction of each offset lies in the inner ball -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}
variable {N j₁ m₁ : ℕ} {w₀ f₁ f₂ f₃ : ℝ → Velocity → ℝ} {P₀ P₃ : ℝ → Velocity → E}
variable {x₃ : Velocity} {b₀' : ℝ}
variable {Λ Λ₁ Λ₂ : Measure (ℝ × Velocity)} {a₁ : ℝ × Velocity}

open Metric

def innerMass (B ε : ℝ) := ε * exp (-(B+2)) * volume.real (ball (0:Velocity) 1)

theorem innerMass_pos (B : ℝ) (hε : 0 < ε) : 0 < innerMass B ε := by
  have hp : 0 < volume.real (ball (0:Velocity) 1) := ENNReal.toReal_pos
    (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  unfold innerMass
  positivity

theorem shape_lower (hB : 0 ≤ B) (hR : 1 ≤ R) (hv : v ∈ ball (0:Velocity) R⁻¹) :
    exp (-(B+2)) ≤ shape B R v := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  rw [Metric.mem_ball,dist_zero_right,← one_div,lt_div_iff₀ hr,mul_comm] at hv
  have hn : ‖v‖ ≤ 1 := (le_mul_of_one_le_left (norm_nonneg v) hR).trans hv.le
  have hq : root R v ≤ 2 := by
    rw [root,Real.sqrt_le_iff,← mul_pow]
    exact ⟨by norm_num,by nlinarith [mul_nonneg hr.le (norm_nonneg v)]⟩
  rw [shape,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hB]

theorem inner_volume (hR : 0 < R) :
    volume.real (ball (0:Velocity) R⁻¹) = (R^3)⁻¹ * volume.real (ball (0:Velocity) 1) := by
  rw [measureReal_def,Measure.addHaar_ball_of_pos _ _ (inv_pos.mpr hR),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),inv_pow]
  simp only [Velocity,finrank_euclideanSpace_fin,measureReal_def]

theorem offset_lower (hB : 0 ≤ B) (hε : 0 < ε) (hR : 1 ≤ R) :
    innerMass B ε*packetMass R ≤ (offset B ε R).real (ball 0 R⁻¹) := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hi := (offset_mass_expected hB hε hr).integrable
  rw [offset,density_real hi (fun v => (offset_pos hε hr B v).le) measurableSet_ball]
  let L := ε * (siteWeight R * exp (-(B+2)))
  have hu : IntegrableOn (fun _ : Velocity => L) (ball 0 R⁻¹) :=
    integrableOn_const measure_ball_lt_top.ne
  have hl : ∀ v ∈ ball (0:Velocity) R⁻¹, L ≤ offsetDensity B ε R v := fun _ hv =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (shape_lower hB hR hv)
      (siteWeight_pos hr).le) hε.le
  refine le_trans (le_of_eq ?_) (setIntegral_mono_on hu hi.integrableOn measurableSet_ball hl)
  rw [setIntegral_const,smul_eq_mul,inner_volume hr]
  unfold L innerMass siteWeight
  field_simp

end Packets

end FengWangKac.Boltzmann
