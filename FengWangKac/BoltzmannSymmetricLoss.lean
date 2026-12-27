import FengWangKac.BoltzmannShortEntropy

/-! # Symmetrization and monotonicity of the entropy dissipation -/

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

def symmetricLoss (F : Configuration n → ℝ) (i j : Fin n) (z : Attempt n) :=
  (F (nextState i j z) - F z.1) * (log (F (nextState i j z)) - log (F z.1))

theorem ProductBarriers.positive (h : ProductBarriers F c C a A)
    (hc : 0 < c) : ∀ᵐ V ∂volume, 0 < F V :=
  h.mono fun V hv => (profile_positive hc A V).trans_le hv.1

theorem ell_flip {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)*(log y-log x) = ell x y + ell y x := by
  rw [ell,ell,log_div hy.ne' hx.ne',log_div hx.ne' hy.ne']
  ring

theorem Jump.symmetrize {Ω : Type*} [MeasurableSpace Ω] {π₁ : Measure Ω}
    (J₀ : Jump π₁) {P₀ Q₀ : Ω × Direction → ℝ}
    (hi : Integrable P₀ J₀.law)
    (he : Q₀ =ᵐ[J₀.law] fun z => P₀ z + P₀ (J₀.flip z)) :
    Integrable Q₀ J₀.law ∧ (∫ z, P₀ z ∂J₀.law) = 1/2 * ∫ z, Q₀ z ∂J₀.law := by
  have hj : Integrable (fun z => P₀ (J₀.flip z)) J₀.law :=
    J₀.balanced.integrable_comp_of_integrable hi
  refine ⟨(hi.add hj).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add hi hj,J₀.balanced.integral_comp' P₀]
  ring

theorem ProductBarriers.symmetric (h : ProductBarriers F c C a A)
    (hf : TwoGaussians f c C a A) (hi : Integrable F)
    (hw : W.pair.Bounded K) (hij : i ≠ j) :
    Integrable (symmetricLoss F i j) (W.particle hij).law ∧
    costPair W F (tensorDensity baseThermal) i j =
      1/2 * ∫ z, symmetricLoss F i j z ∂(W.particle hij).law := by
  let J := W.particle hij
  rw [costPair_loss W hij]
  refine J.symmetrize (h.event_integrable hf hi.1 hw hij) ?_
  have hp := h.positive hf.lower_pos
  filter_upwards [J.ae_first hp,J.ae_target hp] with z hx hy
  have he (z) : nextState i j z = J.target z := (W.particle_target hij z).symm
  have hu : (J.flip z).1 = J.target z := rfl
  simp only [symmetricLoss,eventLoss,he,J.target_flip,hu]
  exact ell_flip hx hy

theorem ProductBarriers.dissipation (h : ProductBarriers F c C a A)
    (hf : TwoGaussians f c C a A) (hi : Integrable F) (hw : W.pair.Bounded K) :
    entropyLoss W F = 1/2 * normalization n *
      pairs (fun i j => ∫ z, symmetricLoss F i j z ∂W.particleLaw i j) := by
  rw [entropyLoss,Boltzmann.dissipation,mul_comm (1/2:ℝ),mul_assoc,pairs_mul _ (1/2)]
  exact congrArg (_ * ·) (pairs_agree fun _ _ hij => (h.symmetric hf hi hw hij.ne).2)

theorem ProductBarriers.loss_mono (h : ProductBarriers F c C a A)
    (hf : TwoGaussians f c C a A) (hi : Integrable F) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (hw' : W'.pair.Bounded D) (hd : ∀ z, W' z ≤ W z) :
    entropyLoss W' F ≤ entropyLoss W F := by
  refine mul_le_mul_of_nonneg_left (pairs_mono fun i j hij => ?_) (normalization_pos hn).le
  rw [costPair_loss W hij.ne,costPair_loss W' hij.ne,
    (W.particle hij.ne).law_integral,(W'.particle hij.ne).law_integral]
  have hj := h.event_integrable hf hi.1 hw hij.ne
  have hj' := h.event_integrable hf hi.1 hw' hij.ne
  refine integral_mono_ae ((W'.particle hij.ne).law_integrable.mp hj')
    ((W.particle hij.ne).law_integrable.mp hj) ?_
  have hp := h.positive hf.lower_pos
  have ht := (particleReversal_preserving hij.ne).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst.ae hp)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,ht] with z hx hy
  rw [particleReversal_fst] at hy
  exact mul_le_mul_of_nonneg_right (hd (event i j z)) (ell_nonneg hx.le hy)

end FengWangKac.Boltzmann
