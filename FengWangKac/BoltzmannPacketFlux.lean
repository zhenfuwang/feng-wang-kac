import FengWangKac.BoltzmannPacketDensityStart

/-! # Dominating transverse test increments by a finite angular integral -/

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

def hitRate (b : Angular) (p : Pair) (S : Set Velocity) :=
  (hits p S).indicator (fun σ => b (dot (incoming p) σ))

theorem hitRate_integrable (hb : PowerAngles b β ν₀ (π/2) l D) (p : Pair)
    (hm : MeasurableSet H₁) : Integrable (hitRate b p H₁) surface := by
  have hi := hits_meas p hm
  refine (integrable_indicator_iff hi).mpr ?_
  refine ⟨(b.measurable.comp (measurable_dot (incoming p))).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp_rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (b.nonneg _)]
  rw [← rays_apply _ _ hi]
  exact lt_of_le_of_lt ((measure_mono (t := {σ | dot (incoming p) σ ∈ strip}) (fun _ hx => hx.1)).trans (strip_total hb _))
    ENNReal.ofReal_lt_top

theorem hitRate_integral (b : Angular) (p : Pair) (hm : MeasurableSet H₁) :
    (∫ σ, hitRate b p H₁ σ ∂surface) = (rays b (incoming p)).real (hits p H₁) := by
  rw [hitRate,integral_indicator (hits_meas _ hm),rays_real _ _ (hits_meas _ hm)]

structure UnitTest (ψ : Velocity → ℝ) (U : Set Velocity) : Prop where
  bounds : ∀ v, ψ v ∈ Icc (0:ℝ) 1
  support : ∀ v, ψ v ≠ 0 → v ∈ U

theorem flux_hit (hb : b.Folded) (hr : 0 < R)
    (hs : s ∈ locations R) (ht : t ∈ locations R)
    (hv : Near R s v) (hw : Near R t w) (hu : H₁ ⊆ separated (7*R/10))
    (hψ : UnitTest ψ H₁) (σ : Direction) :
    b (dot (incoming (v,w)) σ) * weakFlux ψ (v,w) σ ≤ 2*hitRate b (v,w) H₁ σ := by
  let p := (v,w)
  let c := dot (incoming p) σ
  have hp : 0 ≤ hitRate b p H₁ σ := Set.indicator_nonneg (fun _ _ => b.nonneg _) _
  have hl : 0 ≤ Boltzmann.pairSum ψ p := add_nonneg (hψ.bounds _).1 (hψ.bounds _).1
  by_cases he : b c = 0
  · change b c * weakFlux ψ p σ ≤ _
    rw [he,zero_mul]
    exact mul_nonneg two_pos.le hp
  by_cases hx : 0 < weakFlux ψ p σ
  · have h : (outgoing p σ).1 ∈ H₁ ∨ (outgoing p σ).2 ∈ H₁ := by
      by_contra! h
      have ha := not_not.mp (mt (hψ.support _) h.1)
      have hd := not_not.mp (mt (hψ.support _) h.2)
      rw [weakFlux,Boltzmann.pairSum,ha,hd] at hx
      linarith
    have h₁ : Reaches R (v,w) σ := h.imp (fun hx => hu hx) (fun hx => hu hx)
    have ho := (reach_select hr hs ht hv hw h₁).1.2
    have h₂ : σ ∈ hits p H₁ := ⟨reach_strip hr hv hw ho h₁ (hb _ he).1,h⟩
    change b c * weakFlux ψ p σ ≤ 2*hitRate b p H₁ σ
    rw [hitRate,Set.indicator_of_mem h₂,mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (b.nonneg _)
    rw [weakFlux,Boltzmann.pairSum]
    linarith only [hl,(hψ.bounds (outgoing p σ).1).2,(hψ.bounds (outgoing p σ).2).2]
  exact (mul_nonpos_of_nonneg_of_nonpos (b.nonneg _) (not_lt.mp hx)).trans
    (mul_nonneg two_pos.le hp)

end Packets

end FengWangKac.Boltzmann
