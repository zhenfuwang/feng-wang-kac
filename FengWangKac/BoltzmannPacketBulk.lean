import FengWangKac.BoltzmannPacketMix

/-! # Excluding all retained pairs except the two orders of opposite packets -/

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

def current (μ : Measure Velocity) (R : ℝ) := longLaw R μ + shortLaw R μ

instance current_finite [IsFiniteMeasure μ] (R : ℝ) : IsFiniteMeasure (current μ R) := by
  unfold current
  infer_instance

theorem Offsets.locations_ae (ho : Offsets μ R M) :
    ∀ᵐ v ∂current μ R, ∃ s ∈ locations R, Near R s v := by
  rw [current,ae_add_measure_iff]
  constructor
  · filter_upwards [ho.long] with v hv
    obtain ⟨s,hs,hv⟩ := hv
    exact ⟨s,right_location hs,hv⟩
  filter_upwards [ho.short] with v hv
  exact ⟨-R,left_location R,hv⟩

theorem Response.current_mean (hG : Response G₁ R γ b H₁) (hr : 0 < R) (ho : Offsets μ R M)
    (hi : Integrable G₁ ((current μ R).prod (current μ R))) :
    meanPair G₁ (current μ R) (current μ R) = 2*meanPair G₁ (longLaw R μ) (shortLaw R μ) := by
  haveI := ho.finite
  have h₁ : meanPair G₁ (longLaw R μ) (longLaw R μ) = 0 := by
    refine mean_zero_of_ae ho.long ho.long ?_
    rintro v w ⟨s,hs,hv⟩ ⟨t,ht,hw⟩
    refine hG.vanishes hr (right_location hs) (right_location ht) hv hw ?_
    exact abs_le.mpr ⟨by linarith only [hr,hs.1,ht.2],by linarith only [hr,hs.2,ht.1]⟩
  have h₂ : meanPair G₁ (shortLaw R μ) (shortLaw R μ) = 0 := by
    refine mean_zero_of_ae ho.short ho.short (fun _ _ hv hw =>
      hG.vanishes hr (left_location R) (left_location R) hv hw ?_)
    simpa using hr.le
  unfold current at *
  rw [split_mean hG.symmetric hi,h₁,h₂,zero_add,add_zero]

theorem Response.bulk [IsFiniteMeasure ν] (hG : Response G₁ R γ b H₁) (hr : 0 < R)
    (hc : ∀ᵐ v ∂ν, Near R 0 v) (ho : Offsets μ R M)
    (hi : Integrable G₁ ((ν+current μ R).prod (ν+current μ R))) :
    meanPair G₁ (ν+current μ R) (ν+current μ R) =
      2 * meanPair G₁ (longLaw R μ) (shortLaw R μ) := by
  haveI := ho.finite
  have h₁ : meanPair G₁ ν ν = 0 :=
    mean_zero_of_ae hc hc fun _ _ hv hw => hG.vanishes hr (zero_location _) (zero_location _) hv hw
      (by simpa using hr.le)
  have h₂ : meanPair G₁ ν (current μ R) = 0 := by
    refine mean_zero_of_ae hc ho.locations_ae ?_
    rintro v w hv ⟨s,hs,hw⟩
    refine hG.vanishes hr (zero_location _) hs hv hw ?_
    rw [zero_sub,abs_neg,abs_le]
    exact locations_le hr.le hs
  rw [split_mean hG.symmetric hi,h₁,h₂,hG.current_mean hr ho (split_integrable hi).2.2]
  ring

end Packets

end FengWangKac.Boltzmann
