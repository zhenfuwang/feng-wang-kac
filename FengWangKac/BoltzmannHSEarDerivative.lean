import FengWangKac.BoltzmannHSEarHeight

/-! # Time regularity and differentiation at a spatial maximizer -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}

theorem height_change (hf : Density f) (hg : Density g) (hp : Probe r ψ) (hX : 1 ≤ X) :
    height X ψ f - height X ψ g ≤ velocityL1 f g := by
  obtain ⟨x,hx⟩ := exists_top hf hp hX
  rw [hx.height_eq]
  refine (sub_le_sub_left (at_height hg hp hX x) _).trans ?_
  rw [tapered,tapered,← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_of_nonneg (gate_nn _ _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (gate_le _ _)).trans
    (hp.sample_dist hf hg x)

def maximum (X : ℝ) (ψ : Velocity → ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  height X ψ (u t)

theorem maximum_lip (hl : S.Limit φ u) (hp : Probe r ψ) (hX : 1 ≤ X) :
    LipschitzOnWith ⟨S.modulus,S.modulus_pos.le⟩ (maximum X ψ u) (Ici 0) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq,Real.dist_eq,abs_le']
  change _ ≤ S.modulus * _ ∧ _ ≤ S.modulus * _
  refine ⟨(height_change (hl.density s hs) (hl.density t ht) hp hX).trans
    (hl.lipschitz hs ht),?_⟩
  rw [neg_sub,abs_sub_comm]
  exact (height_change (hl.density t ht) (hl.density s hs) hp hX).trans
    (hl.lipschitz ht hs)

theorem deriv_maximum (hl : S.Limit φ u) (hp : Probe r ψ) (hX : 1 ≤ X)
    (ht : 0 < t) (hx : Top X ψ (u t) x)
    (hd : DifferentiableAt ℝ (maximum X ψ u) t) :
    deriv (maximum X ψ u) t = variation b γ X ψ (u t) x := by
  have hh : IsLocalMin (fun a => maximum X ψ u a - tapered X ψ (u a) x) t := by
    filter_upwards [Ici_mem_nhds ht] with a ha
    change height X ψ (u t)-tapered X ψ (u t) x ≤ height X ψ (u a)-tapered X ψ (u a) x
    rw [hx.height_eq,sub_self]
    exact sub_nonneg.mpr (at_height (hl.density a ha) hp hX x)
  exact sub_eq_zero.mp (hh.hasDerivAt_eq_zero (hd.hasDerivAt.sub (tapered_deriv hl ht hp X x)))

theorem maximum_ae (hl : S.Limit φ u) (hp : Probe r ψ) (hX : 1 ≤ X) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      ∃ x, Top X ψ (u t) x ∧ HasDerivAt (maximum X ψ u) (variation b γ X ψ (u t) x) t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (maximum_lip hl hp hX).ae_differentiableWithinAt_of_mem_real]
    with t ht hd
  have ht' := mem_Ioi.mp ht
  have hh := (hd (mem_Ici.mpr ht'.le)).differentiableAt (Ici_mem_nhds ht')
  obtain ⟨x,hx⟩ := exists_top (hl.density t ht'.le) hp hX
  refine ⟨x,hx,?_⟩
  rw [← deriv_maximum hl hp hX ht' hx hh]
  exact hh.hasDerivAt

theorem maximum_gap (hl : S.Limit φ u) (hr : 0 < r) (hh : ‖h‖ ≤ r)
    (hX : 1 ≤ X) (ht : 0 ≤ t) :
    maximum X (gap r h) u t ≤ maximum X (cone r) u t := by
  have hf := hl.density t ht
  refine height_le hf (probe_gap hr hh) hX fun x => le_trans ?_
    (at_height hf (probe_cone hr) hX x)
  apply mul_le_mul_of_nonneg_left _ (gate_nn _ _)
  refine integral_mono ((probe_gap hr hh).int hf x) ((probe_cone hr).int hf x) fun v => ?_
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (cone_mem hr _).1) (hf.nonneg _)

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
