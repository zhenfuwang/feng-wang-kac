import FengWangKac.BoltzmannShortDrop

/-! # Invariant two-sided Gaussian bounds for the bounded-frequency particle flow -/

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

def ProductBarriers (F : Configuration n → ℝ) (c C a A : ℝ) :=
  ∀ᵐ V ∂volume, F V ∈ Icc (profile c A V) (profile C a V)

theorem LogSlice.barriers (hf : LogSlice f c C a A L) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (ht : 0 ≤ t) :
    ProductBarriers (hf.datum.boundedFlow hn hw t) c C a A := by
  have ha := hf.bounds.exponent
  have hl : upper n c ha ≤ hf.datum.initial n := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [upper_ae n c ha,hf.datum.initial_ae n] with V hv hx
    rw [hv,hx]
    exact (hf.bounds.tensor V).1
  have he := Form.monotone_flow (particle_abs hn hw) ht hl
  rw [Form.flow_fixed ht ((upper_envelope n c ha).energy hn hw)] at he
  filter_upwards [(Lp.coeFn_le _ _).mpr he,upper_ae n c ha,
    (hf.datum.bounded_law hn hw ht).bounds] with V hv hy hx
  exact ⟨hy.ge.trans hv,hx.2⟩

theorem profile_positive (hc : 0 < c) (A : ℝ) (V : Configuration n) :
    0 < profile c A V := by
  rw [profile_eq]
  exact mul_pos (pow_pos hc _) (exp_pos _)

theorem profile_target (W : Rate) (hij : i ≠ j) (c A : ℝ) (z : Attempt n) :
    profile c A ((W.particle hij).target z) = profile c A z.1 := by
  rw [profile_eq, profile_eq,Rate.particle_target,nextState,conserved]

def lossEnvelope (c C a A : ℝ) (V : Configuration n) :=
  entropyEnvelope c C a A V + profile C a V

theorem TwoGaussians.loss_integrable (h : TwoGaussians f c C a A) :
    Integrable (lossEnvelope (n := n) c C a A) :=
  h.envelope_integrable.add (profile_integrable C h.decay)

theorem loss_envelope_bound (h : TwoGaussians f c C a A)
    (hx : F V ∈ Icc (profile c A V) (profile C a V))
    (hy : y₁ ∈ Icc (profile c A V) (profile C a V)) :
    ‖ell (F V) y₁‖ ≤ lossEnvelope c C a A V := by
  have hp := profile_positive h.lower_pos A V
  have hp' := hp.trans_le hx.1
  have h' : TwoGaussians (bell c A) c C a A :=
    ⟨h.lower_pos,h.upper_pos,h.decay,h.exponent,fun _ => le_rfl,
      fun v => (h.lower v).trans (h.upper v)⟩
  have hu := h'.envelope (F := F) (V := V) ⟨hp'.le,hx.2⟩
  change ‖F V * log (F V / profile c A V)‖ ≤ entropyEnvelope c C a A V at hu
  rw [Real.norm_of_nonneg (ell_nonneg hp'.le (hp.trans_le hy.1)),ell,lossEnvelope]
  have he := mul_le_mul_of_nonneg_left (log_le_log (div_pos hp' (hp.trans_le hy.1))
    (div_le_div_of_nonneg_left hp'.le hp hy.1)) hp'.le
  exact add_le_add ((sub_le_self _ hp'.le).trans (he.trans ((le_abs_self _).trans hu))) hy.2

end FengWangKac.Boltzmann
