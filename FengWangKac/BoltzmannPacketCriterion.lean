import FengWangKac.BoltzmannPacketCreation

/-! # A one-particle criterion for the logarithmic obstruction to a uniform inverse-particle rate -/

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

structure InputBounds (f : Velocity → ℝ) (R c : ℝ) : Prop where
  first : c * packetMass R ≤ ∫ v in Packets.first R, f v
  second : c * packetMass R ≤ ∫ v in Packets.second R, f v
  tails : (∫ v in separated (R/2), f v) ≤ exp (-16*1000^2*R^2)

theorem ready (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : γ ≤ 0)
    (hr : 100 ≤ R) (ht : t ∈ window R) (hα : 0 < α)
    (hi : InputBounds f R α) [IsFiniteMeasure μ]
    (hc : Concentration μ R (t*intensity γ R) M) :
    Ready f μ b γ (creation b γ * α^2) (max (creation b γ) (M^2)) R t := by
  have hp := creation_pos hb γ
  have h₁ : 1 ≤ R := by linarith
  have h₂ : 0 ≤ creation b γ * R^γ := by positivity
  refine ⟨pattern hr,_,⟨h₂,?_⟩,?_,hi.tails.trans ht.1,packet_cutoffs hb hγ hr,
    hc.product hr (le_max_right _ _)⟩
  · exact le_max_of_le_left (mul_le_of_le_one_right hp.le (rpow_le_one_of_one_le_of_nonpos h₁ hγ))
  have hx : 0 ≤ α*packetMass R := by unfold packetMass; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul hi.first hi.second hx (hx.trans hi.first)) h₂)
  unfold intensity
  exact le_of_eq (by ring)

theorem logarithmic_obstruction (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l K) (hα : 0 < α)
    (hi : ∀ᶠ j in atTop, InputBounds f (scale j) α)
    (hc : ∀ᶠ j in atTop, ∀ t ∈ window (scale j), ∀ n : ℕ, 2 ≤ n →
      IsProbabilityMeasure (π₁ n t) ∧
      Concentration (π₁ n t) (scale j) (t*intensity γ (scale j)) M) :
    Lower (fun _ hn => hf.datum.solution hn hb.folded hγ.nonpos) π₁ γ := by
  have hp := creation_pos hb γ
  refine packet_lower hf hγ hb (mul_pos hp (sq_pos_of_pos hα))
    (hp.trans_le (le_max_left _ (M^2))) ?_
  filter_upwards [hi,hc,scale_top.eventually (eventually_ge_atTop 100)] with j hj hx hr t ht n hn
  obtain ⟨hm,hy⟩ := hx t ht n hn
  haveI := hm
  exact ⟨hm,ready hb hγ.nonpos hr ht hα hj hy⟩

theorem Lower.normalized (hl : Lower X (fun _ t => velocityLaw (u t)) γ)
    (hu : ∀ᶠ t in 𝓝[>] (0:ℝ), PositiveDensity (u t) ∧
      ∀ n : ℕ, ∀ hn : 2 ≤ n, EntropyPair (X n hn t) (tensorDensity (u t))) :
    ∃ c : ℝ, 0 < c ∧ ∃ times : ℕ → ℝ, (∀ n, 0 < times n) ∧ Tendsto times atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, times n ≤ (n:ℝ)^((-5:ℝ)/6) ∧
        times n ≤ (log n)^((6-γ)/2) * (n:ℝ)^((-7:ℝ)/8) ∧
        ∀ hn : 2 ≤ n, c * log n ^ 3 / (n:ℝ) ≤
          normalizedEntropy (X n hn (times n)) (tensorDensity (u (times n))) := by
  obtain ⟨c,hc,t,hp,hz,he⟩ := hl
  have ht : Tendsto t atTop (𝓝[>] (0:ℝ)) :=
    tendsto_inf.mpr ⟨hz,tendsto_principal.mpr (Eventually.of_forall hp)⟩
  refine ⟨c,hc,t,hp,hz,?_⟩
  filter_upwards [he,ht.eventually hu] with n hn hf
  exact ⟨hn.1,hn.2.1,fun h => to_density hf.1 (hf.2 n h) (by omega) (hn.2.2 h)⟩

end Packets

end FengWangKac.Boltzmann
