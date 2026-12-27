import FengWangKac.BoltzmannPacketAngular

/-! # Finite upper bounds away from grazing and positivity of the selected belt -/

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

theorem rays_bounds (hb : PowerAngles b β ν₀ θ l D) (e : Direction)
    (ha : 0 < a) (hS : MeasurableSet U₁) (hs : U₁ ⊆ Icc a θ) :
    ENNReal.ofReal (l * θ^(-1-ν₀)) * volume U₁ ≤ rays b e (directions e U₁) ∧
    rays b e (directions e U₁) ≤ ENNReal.ofReal (D * a^(-1-ν₀)) * volume U₁ := by
  have h₁ : U₁ ⊆ Ioc 0 θ := fun _ hu => ⟨ha.trans_le (hs hu).1,(hs hu).2⟩
  have he : -1-ν₀ ≤ 0 := by linarith only [hb.exponent.1]
  rw [rays_power hb e hS h₁,← setLIntegral_const,← setLIntegral_const]
  constructor
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with t ht
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (h₁ ht).1 (hs ht).2 he) hb.lower_pos.le).trans (hb.lower t (h₁ ht)))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hS] with t ht
  exact ENNReal.ofReal_le_ofReal ((hb.upper t (h₁ ht)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha (hs ht).1 he) hb.upper_pos.le))

theorem belt_meas : MeasurableSet belt := measurableSet_Ioc

theorem belt_subset : belt ⊆ Icc (1/2:ℝ) (π/2) :=
  fun _ ht => ⟨belt_floor.trans ht.1.le,ht.2⟩

def beltMass (b : Angular) := (angleMeasure b).real belt

theorem belt_positive (hb : PowerAngles b β ν₀ (π/2) l D) : 0 < beltMass b := by
  have h := rays_bounds hb pole (by norm_num : (0:ℝ) < 1/2) belt_meas belt_subset
  rw [rays_marginal b pole belt_meas] at h
  have hl : 0 < volume belt := by
    rw [belt,Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (arccos_lt_pi_div_two.mpr (by norm_num)))
  have hu : volume belt ≠ ⊤ := by rw [belt,Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have := hb.lower_pos
  exact ENNReal.toReal_pos (ne_of_gt ((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hl.ne').trans_le h.1))
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu) h.2)

theorem belt_integral (b : Angular) (e : Direction) :
    (∫ σ in directions e belt, b (dot e σ) ∂surface) = beltMass b := by
  rw [← rays_real _ _ (directions_meas e belt_meas),Measure.real,rays_marginal _ _ belt_meas]
  rfl

end Packets

end FengWangKac.Boltzmann
