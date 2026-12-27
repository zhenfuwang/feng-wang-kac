import FengWangKac.BoltzmannPacketInformationReal

/-! # Detecting gain cost by the packet fibers -/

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
open Uniformization
variable {k₁ k₂ k₃ D₁ D₂ D₃ Q₀ P₀ γ₀ A₅ A₆ L₅ L₆ M₅ M₆ : ℝ}
variable {π₀' : Measure Pair} {m₀ : ℝ → ℝ} {S₃ S₄ : Set Pair}
variable {F₁ F₂ : Pair → ℝ} {v₁ v₂ : Velocity} {P' : Set Velocity}
variable {d₁ d₂ d₃ Q₁ Q₂ : ℝ}

theorem tube_energy (hr : 100 ≤ R) (p : Pair) (hp : p ∈ tube R 6) :
    energy p ≤ (3*R)^2 := by
  have h₁ := (tube_zone (v := p.1) (w := p.2) hr hp).1
  have h₂ := (tube_zone hr (tube_symmetric R 6 p.1 p.2 hp)).1
  unfold energy
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h₁ 2,pow_le_pow_left₀ (norm_nonneg _) h₂ 2]

theorem tube_denominator (hw : W.pair.Bounded L) (hf : PlainDensity f) (hr : 100 ≤ R)
    (ht : 0 < t) (hs : 0 < s) (hc : Concentration (velocityLaw f) R (t*s) C)
    (hu : (∫ v in zone R, gainMarginal W f v) ≤ B*s) :
    ((velocityLaw (gainMarginal W f)).prod (velocityLaw f)).real (tube R 6) ≤
      (|C|+1)*B*t*s^2/R^6 := by
  haveI := hf.probability
  haveI : IsFiniteMeasure (velocityLaw (gainMarginal W f)) :=
    weighted_finite (hf.marginal_int hw) (hf.marginal_pos W)
  have hb : 0 ≤ (|C|+1)*(t*s)/R^6 := by positivity
  refine (tube_measure hr hb (μ := velocityLaw (gainMarginal W f))
    (ν := velocityLaw f) (fun z hz => (hc.ball z hz).trans ?_)).trans ?_
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)) (by positivity)
  rw [law_mass (hf.marginal_int hw) (hf.marginal_pos W) (zone_meas R)]
  refine (mul_le_mul_of_nonneg_left hu hb).trans_eq ?_
  ring

theorem optimize_tube (hr : 0 < R) (ht : 0 < t) (hs : 0 < s)
    (ha : 0 < a) (hc : 0 < C) (hx : a*s ≤ x₁) (hy : y₁ ≤ C*t*s^2/R^6) :
    ∃ k : ℝ, a^2/C*R^6/t ≤ 2*k*x₁ - k^2*y₁ := by
  let k := a*R^6/(C*t*s)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k,le_trans (le_of_eq ?_) (sub_le_sub (mul_le_mul_of_nonneg_left hx
    (mul_pos (by norm_num) hk).le) (mul_le_mul_of_nonneg_left hy (sq_nonneg k)))⟩
  unfold k
  field_simp
  ring

theorem tube_cost (hw : W.pair.Bounded L) (hf : PlainDensity f) (hr : 100 ≤ R)
    (ht : 0 < t) (hs : 0 < s) (ha : 0 < a) (hB : 0 < B)
    (hc : Concentration (velocityLaw f) R (t*s) C)
    (hl : a*s ≤ ∫ p in tube R 6, averagedGain W f p)
    (hu : (∫ v in zone R, gainMarginal W f v) ≤ B*s) :
    ENNReal.ofReal (a^2/((|C|+1)*B)*R^6/t) ≤ information W f (3*R) := by
  obtain ⟨k,hk⟩ := optimize_tube (by linarith : 0 < R) ht hs ha
    (by positivity : 0 < (|C|+1)*B) hl (tube_denominator hw hf hr ht hs hc hu)
  exact (ENNReal.ofReal_le_ofReal hk).trans
    (information_dual hw hf (tube_open R 6).measurableSet (tube_energy hr) k)

end Packets

end FengWangKac.Boltzmann
