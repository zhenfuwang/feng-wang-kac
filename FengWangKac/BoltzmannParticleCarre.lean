import FengWangKac.BoltzmannCarre

/-! # A normalized particle square field and the drift inequality -/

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

def carreStep (W : Rate) (i j : Fin n) (Φ : Configuration n → ℝ) (V : Configuration n) :=
  ∫ σ, W (extract i j V,σ) * (Φ (collide i j V σ) - Φ V)^2 ∂surface

def carreMean (W : Rate) (Φ : Configuration n → ℝ) (V : Configuration n) :=
  normalization n * pairs (fun i j => carreStep W i j Φ V)

theorem carreStep_eq (W : Rate) (h : i ≠ j) (Φ : Configuration n → ℝ) :
    carreStep W i j Φ = (W.particle h).carre Φ := by
  funext V
  simp only [Jump.carre,Jump.move,Rate.particle_target]
  rfl

theorem carre_pairing (hw : W.pair.Bounded K) (hi : Integrable F)
    (hm : AEStronglyMeasurable Φ volume) (hb : ∀ V, ‖Φ V‖ ≤ B) :
    Integrable (fun V => F V * carreMean W Φ V) ∧
    expectation F (carreMean W Φ) = normalization n *
      pairs (fun i j => ∫ V, F V * carreStep W i j Φ V) := by
  let P := fun i j V => F V * carreStep W i j Φ V
  have he (i j : Fin n) (hij : i < j) : Integrable (P i j) := by
    unfold P
    rw [carreStep_eq W hij.ne]
    exact (Jump.carre_integral ((Rate.bounded_particle hij.ne hw).square_test hi hm hb).2).1
  have hu (V) : F V * carreMean W Φ V = normalization n * pairs (fun i j => P i j V) := by
    rw [carreMean,mul_left_comm,pairs_mul _ (F V)]
  simp only [expectation,hu]
  refine ⟨(integrable_pairs he).const_mul _,?_⟩
  rw [integral_const_mul,integral_pairs he]

theorem Equilibrium.particle_fixed (h : Equilibrium g) (hg : PositiveDensity g)
    (W : Rate) (hij : i ≠ j) (z : Attempt n) :
    tensorDensity g ((W.particle hij).target z) = tensorDensity g z.1 := by
  have he := (tensor_ratio hg hij z).trans (h.ratio hg _)
  rw [Rate.particle_target]
  exact (div_eq_one_iff_eq (tensorDensity_pos hg.pos z.1).ne').mp he

theorem drift_cost (hn : 2 ≤ n) (hw : W.pair.Bounded K)
    (hi : Integrable F) (hf : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hm : AEStronglyMeasurable Φ volume) (hb : ∀ V, ‖Φ V‖ ≤ B)
    (he : Equilibrium g) (hg : PositiveDensity g) (hp : FiniteProduction W F g k) (s : ℝ) :
    s * ((n:ℝ)⁻¹ * expectation F (master W Φ)) ≤
      dissipation W F g + s^2 * expectation F (carreMean W Φ) := by
  have hh := pairs_mono (n := n)
    (A := fun i j => s * ∫ V, F V * step W i j Φ V)
    (B := fun i j => costPair W F (tensorDensity g) i j +
      s^2 * ∫ V, F V * carreStep W i j Φ V)
  have hu := mul_le_mul_of_nonneg_left (hh (fun i j hij => by
    rw [costPair_eq W _ _ hij.ne,step_eq W hij.ne,carreStep_eq W hij.ne]
    exact (Rate.bounded_particle hij.ne hw).carre_bound hi hm hb
      (hp.pair _ _ hij.ne) hf (tensorDensity_pos hg.pos) (he.particle_fixed hg _ hij.ne) s))
      (normalization_pos hn).le
  rw [← pairs_mul,pairs_add,← pairs_mul] at hu
  rw [(carre_pairing hw hi hm hb).2,expectation,
    pairing_formula W Φ F (fun _ _ hij => step_test_integrable hw hi hm hb hij),dissipation]
  unfold normalization at hu ⊢
  linarith only [hu]

end FengWangKac.Boltzmann
