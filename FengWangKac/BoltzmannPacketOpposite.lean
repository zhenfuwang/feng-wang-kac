import FengWangKac.BoltzmannPacketResponse

/-! # Total and local transverse response of two opposite packets -/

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

def stripCost (ν D M : ℝ) := stripBound ν D * (π/2) * M^2
def ballCost (ν D M A : ℝ) := 128*stripBound ν D*(4*A)^2*400*M^2*(A+2)

theorem right_location (hs : s ∈ segment R) : s ∈ locations R := Or.inr (Or.inr hs)
theorem left_location (R : ℝ) : -R ∈ locations R := Or.inr (Or.inl rfl)
theorem zero_location (R : ℝ) : 0 ∈ locations R := Or.inl rfl

theorem Offsets.mass_product (ho : Offsets μ R M) (hr : 0 < R) :
    ((longLaw R μ).prod (shortLaw R μ)).real univ ≤ (M * packetMass R)^2 := by
  haveI := ho.finite
  haveI := centers_probability hr
  rw [Measure.real,← univ_prod_univ,Measure.prod_prod,longLaw,shortLaw,
    Measure.map_apply long_meas MeasurableSet.univ,Measure.map_apply (short_meas R) MeasurableSet.univ,
    Set.preimage_univ,Set.preimage_univ,← univ_prod_univ,Measure.prod_prod,show centers R univ = 1 from measure_univ,
    mul_one,ENNReal.toReal_mul,← sq]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg ho.mass _

theorem Response.opposite_total (hG : Response G₁ R γ b H₁) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : γ ≤ 0) (hr : 0 < R) (ho : Offsets μ R M)
    (hi : Integrable G₁ ((longLaw R μ).prod (shortLaw R μ))) :
    (∫ p, G₁ p ∂(longLaw R μ).prod (shortLaw R μ)) ≤ stripCost ν₀ D M * intensity γ R := by
  haveI := ho.finite
  have hu := stripBound_pos hb
  let B := stripBound ν₀ D * (π/2)
  have hp : 0 ≤ B := by unfold B; positivity
  refine le_trans (integral_mono_ae hi (integrable_const (R^γ * B)) ?_) ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae ho.long,
      Measure.quasiMeasurePreserving_snd.ae ho.short] with p hx hy
    obtain ⟨s,hs,he⟩ := hx
    exact hG.estimate hr hγ (right_location hs) (left_location _) he hy hp
      (fun _ => (measure_mono (fun _ h => h.1)).trans (strip_total hb _))
  · rw [integral_const,smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (ho.mass_product hr) (by positivity)).trans_eq ?_
    unfold stripCost intensity B
    ring

theorem Response.opposite_ball (hG : Response G₁ R γ b H₁) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : γ ≤ 0) (hr : 0 < R) (ho : Offsets μ R M)
    (hi : Integrable G₁ ((longLaw R μ).prod (shortLaw R μ)))
    (hz : z ∈ zone R) (ha : 0 ≤ A) (hs : H₁ ⊆ Metric.closedBall z (A/R)) :
    (∫ p, G₁ p ∂(longLaw R μ).prod (shortLaw R μ)) ≤
      ballCost ν₀ D M A * intensity γ R / R^6 := by
  have hp := stripBound_pos hb
  let B := 128*stripBound ν₀ D*(4*A/R^2)^2
  have hB : 0 ≤ B := by unfold B; positivity
  refine le_trans (ho.opposite hr ha (by positivity : 0 ≤ R^γ * B) z hG.measurable hi ?_ ?_) ?_
  · intro ξ hξ η hη s hs'
    refine hG.estimate hr hγ (right_location hs') (left_location _)
      (long_near _ hξ) (short_near hη) hB ?_
    intro h
    refine le_trans ?_ (hit_mass hb hr h ha z)
    exact measure_mono fun _ hx => ⟨hx.1,hx.2.imp (fun he => hs he) (fun he => hs he)⟩
  · intro ξ hξ η hη s hs' hg
    obtain ⟨σ,hσ⟩ := hG.positive_hit (right_location hs') (left_location _)
      (long_near _ hξ) (short_near hη) hg
    exact output_location hr hs' hz (σ := σ) (hσ.imp (fun he => hs he) (fun he => hs he))
  · unfold B intensity ballCost
    field_simp
    exact le_of_eq (by ring)

end Packets

end FengWangKac.Boltzmann
