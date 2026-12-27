import FengWangKac.BoltzmannPacketSingleGain

/-! # A lower bound whenever the selected collisions are retained -/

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

theorem input_creation (hr : 100 ≤ R) (hα : 0 < α) (hi : InputBounds f R α)
    (hc : 0 < d₀) (γ : ℝ) :
    d₀*α^2*intensity γ R ≤ d₀*R^γ*(pattern hr).inputMass f := by
  have hx := (mul_pos hα (packetMass_pos R)).le
  have hR : 0 < R := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul hi.first hi.second hx (hx.trans hi.first))
    (by positivity : 0 ≤ d₀*R^γ))
  unfold intensity
  exact le_of_eq (by ring)

theorem retained_lower (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hw : W.pair.Bounded K)
    (hd : ∀ z, W z ≤ full b γ z) (hα : 0 < α)
    (hi : ∀ᶠ j in atTop, InputBounds f (scale j) α)
    (hg : ∀ᶠ R in atTop, Creates W (separated (R/2)) (first R) (second R) (tube R 5) R
      (creation b γ * R^γ))
    (hc : ∀ᶠ j in atTop, ∀ t ∈ window (scale j), IsProbabilityMeasure (curve t) ∧
      Concentration (curve t) (scale j) (t*intensity γ (scale j)) M) :
    Lower (fun _ hn => hf.datum.boundedFlow hn hw) (fun _ => curve) γ := by
  let p := creation b γ * α^2
  let q := max (creation b γ) (M^2)
  have hp := creation_pos hb γ
  have h₁ : 0 < p := mul_pos hp (sq_pos_of_pos hα)
  have h₂ : 0 < q := hp.trans_le (le_max_left _ _)
  let δ := fraction p q
  have hδ := fraction_bounds h₁ h₂
  refine ⟨_,lowerConstant_pos h₁ h₂,observation γ δ,observation_pos γ hδ.1,
    observation_zero hγ hδ,?_⟩
  filter_upwards [index_top.eventually hi,index_top.eventually hc,radius_top.eventually hg,
    radius_top.eventually (eventually_ge_atTop 100),observation_window hγ hδ,
    observation_power hγ hδ.2,observation_refined hγ.nonpos hδ.2,
    radius_top.eventually (gain_lower hγ h₁ 0 C a L q K b f)]
    with n hn hx hs hr ht hu hv hgain
  refine ⟨hu,hv,?_⟩
  intro hn₂
  let t := observation γ δ n
  obtain ⟨hμ,hy⟩ := hx t ht
  haveI := hμ
  have hr' : 1 ≤ radius n := by linarith
  have hR := radius_pos n
  have hd' : creation b γ * radius n^γ ∈ Icc (0:ℝ) q := by
    exact ⟨by positivity,le_max_of_le_left (mul_le_of_le_one_right hp.le
      (rpow_le_one_of_one_le_of_nonpos hr' hγ.nonpos))⟩
  have hg' := hgain t ht (pattern hr) _ hd' (input_creation hr hα hn hp γ)
  have hm := trade (pattern hr) h₁ h₂ (hy.product hr (le_max_right _ _)) hg'
    (balance γ δ (by omega : 0 < n))
  have hT := time_bounds ht
  exact (ENNReal.ofReal_le_ofReal hm).trans
    (single_trade (pattern hr) hf hn₂ hw hγ hb.folded hd hs ⟨hT.1.le,hT.2⟩
      (hn.tails.trans ht.1))

end Packets

end FengWangKac.Boltzmann
