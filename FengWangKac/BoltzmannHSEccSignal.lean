import FengWangKac.BoltzmannHSEcbOrder

/-! # Integrable signed samples and the endpoint oscillation of the strong collision operator -/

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


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow
structure Signal (f : Velocity → ℝ) : Prop where
  measurable : Measurable f
  integrable : Integrable f

theorem flux_signal (hl : S.Limit φ u) (ht : 0 ≤ t) : Signal (flux b γ (u t)) := by
  have hm := (flux_joint b γ hl.joint).comp
    (show Measurable (fun v : Velocity => (t,v)) from measurable_const.prodMk measurable_id)
  simp only [Function.comp_def] at hm
  exact ⟨hm,flux_integrable (hl.difference_integrable ht)⟩

theorem sample_int (hf : Integrable f) (hp : Probe r ψ) (x : Velocity) :
    Integrable (fun v => ψ (v-x)*f v) :=
  hf.bdd_mul (hp.cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    ⟨1,fun _ => (Real.norm_eq_abs _).trans_le (hp.bound _)⟩

theorem signed_gap (hf : Integrable f) (hr : 0 < r) (x y : Velocity) :
    sample (gap r (y-x)) f x = sample (cone r) f x - sample (cone r) f y := by
  unfold sample
  rw [← integral_sub (sample_int hf (probe_cone hr) x) (sample_int hf (probe_cone hr) y)]
  exact integral_congr_ae (ae_of_all _ fun v => by
    dsimp only
    rw [gap,sub_mul,show v-x-(y-x) = v-y by abel])

theorem oscillation (hf : Stock f ν₀ (X+1) B P M δ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : γ = -2-2*ν₀) (hv : ν₀ < δ)
    (hk : 0 < κ₀) (hF : Floor f (X+1) κ₀)
    (hi : Integrable (Viscosity.difference f) (full b γ).law)
    (he : ∀ r ∈ Ioc (0:ℝ) 1, |total ν₀ G D B M δ κ₀ 4 64 r| ≤ C*r^(3+δ)) :
    Oscillation (flux b γ f) X C radius (δ-ν₀) := by
  intro r hr x hx y hy hxy
  have hs := fixed_separation hr
  have ht := hr.1
  rw [← signed_gap (flux_integrable hi) ht]
  have hu := variation_abs hf hs hb hg hγ hv hk hF (by linarith : ‖x‖ ≤ X+1)
    (by rwa [norm_sub_rev] : ‖y-x‖ ≤ r) hi
  rw [variation,gate,loc_one (by linarith : ‖x‖ ≤ X+1-1),one_pow,one_mul] at hu
  apply le_of_mul_le_mul_left _ (by positivity : 0 < r^ν₀)
  refine (hu.trans ((le_abs_self _).trans (he r ⟨ht,by linarith [hs.short,hs.unit]⟩))).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add ht,show ν₀+(3+(δ-ν₀))=3+δ by ring]

end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
