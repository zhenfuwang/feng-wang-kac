import FengWangKac.BoltzmannPacketOtherScales

/-! # Truncation of the current offsets and the remaining packet centers -/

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

theorem Assembly.central_tail [IsFiniteMeasure μ] (h : Assembly μ ν B ε C)
    (hB : 10^14 ≤ B) (k : ℕ) :
    (ν + exceptLaw B ε k).real (close (scale k))ᶜ ≤
      (C+totalAllowance ε)*exp (-40*scale k^2) := by
  haveI := h.finite
  haveI := h.except_finite k
  have hk := scale_pos k
  rw [measureReal_add_apply,add_mul]
  refine add_le_add ?_ (other_scales hB h.coefficient k)
  exact (h.tail _ (by positivity : 0 ≤ scale k/1000) _ (close_meas _).compl
    (fun _ hv => outside_close hk hv)).trans
    (mul_le_mul_of_nonneg_left (remote_decay (by linarith) _) h.constant)

theorem offset_remote (hB : 10^14 ≤ B) (hε : 0 < ε) (hR : 0 < R) :
    (offset B ε R).real (close R)ᶜ ≤ ε*radialMass 0*exp (-40*R^2) := by
  have hp : packetMass R ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg R])
  have he := mul_nonneg hε.le (radialMass_nonneg 0)
  refine (offset_tail (by linarith) hε hR (by positivity : 0 ≤ R/1000) (close_meas R).compl
    (fun _ hv => outside_close hR hv)).trans ?_
  exact mul_le_mul (mul_le_of_le_one_right he hp) (remote_decay (by linarith) _)
    (exp_pos _).le he

theorem offset_control (hB : 0 ≤ B) (hε : 0 < ε) (hR : 0 < R) (hM : 0 < M)
    (h₀ : ε*radialMass 0 ≤ M) (h₁ : ε*radialMass 1 ≤ M) :
    Offsets ((offset B ε R).restrict (close R)) R M := by
  haveI := offset_finite hB hε hR
  refine ⟨inferInstance,hM,ae_restrict_mem (close_meas _),?_,?_⟩
  · rw [Measure.real,Measure.restrict_apply_univ]
    exact (measureReal_mono (subset_univ _)).trans ((offset_mass hB hε hR).trans
      (mul_le_mul_of_nonneg_right h₀ (packetMass_pos R).le))
  exact (setIntegral_le_integral (offset_integrable hB hε hR)
    (ae_of_all _ norm_nonneg)).trans ((offset_moment hB hε hR).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (packetMass_pos R).le) hR.le))

theorem current_add [IsFiniteMeasure μ] [IsFiniteMeasure ν] (R : ℝ) :
    current (μ+ν) R = current μ R + current ν R := by
  unfold current longLaw shortLaw
  rw [Measure.add_prod,Measure.map_add _ _ long_meas,Measure.map_add _ _ (short_meas R),
    add_add_add_comm]

end Packets

end FengWangKac.Boltzmann
