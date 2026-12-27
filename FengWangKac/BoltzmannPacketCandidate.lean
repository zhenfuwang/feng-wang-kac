import FengWangKac.BoltzmannPacketCore

/-! # A centered Schwartz probability density of energy three -/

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

structure Balanced (B : ℝ) (f : Velocity → ℝ) : Prop where
  totals : Totals f 1 0 3
  components : Components B f
  bounds : ∃ c C L : ℝ, LogSlice f c C (1/512) B L ∧
    ∀ v, ‖fderiv ℝ (fderiv ℝ (logDensity f)) v‖ ≤ L * bracket v^2

theorem candidate_exists (hB : 1 ≤ B) : ∃ f : SchwartzMap Velocity ℝ, Balanced B f := by
  obtain ⟨ε,m,z,A,h⟩ := budget_exists hB
  have hb : 0 < B := zero_lt_one.trans_le hB
  let a := 1/(2*B)
  have ha : a ∈ Ioc (0:ℝ) (1/2) := by
    unfold a
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
  have he : 1/(2*a) = B := by unfold a; field_simp
  let w := axis (correction m z A a)
  have hw : ‖w‖ ≤ 8 := h.correction_bound ha
  obtain ⟨Λ,hΛ,hf⟩ := mixture_candidate hB h ha.1 he hw
  have ht : Totals (blend B Λ) 1 0 3 := by rw [hf]; exact h.candidate_totals ha
  have hg : Components B (blend B Λ) := by rw [hf]; exact candidate_components h ha.1 he hw
  refine ⟨hΛ.schwartz hB,ht,hg,(1+m)⁻¹*(thermalScale a/4),?_⟩
  have hc := thermalScale_pos ha.1
  have hm := h.mass.1
  apply hΛ.slice hB (by positivity) _ ht.mass
  intro v
  rw [hf]
  simpa only [he] using candidate_floor h ha.1 w v

end Packets

end FengWangKac.Boltzmann
