import FengWangKac.BoltzmannTransverseMassSection

/-! # A square integral estimate for averages over transverse sections -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}

theorem Source.square (h : Source g x)
    (hp : 0 < P)
    (htop : ∀ e : Direction, (∫ z in strip (e:Velocity) R a, average g x R a z) ≤ P) :
    Expected volume (fun z => (average g x R a z)^2) (P) := by
  let F := average g x R a
  have h₀ := h.integrable R a
  have h₁ := average_meas h.measurable x R a
  have hi : Integrable (fun z => F z^2) := by
    refine h₀.mono' (h₁.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),sq]
    exact mul_le_of_le_one_right (h.mem R a z).1 (h.mem R a z).2
  obtain ⟨hint,he⟩ := h.pair h₀ h₁ R a
  refine ⟨hi,?_⟩
  simp_rw [pow_two]
  rw [he]
  have ht := h.mass.scale (by positivity : 0 ≤ P)
  rw [mul_one] at ht
  refine (integral_mono hint ht.integrable ?_).trans ht.le
  intro w
  exact (mul_le_mul_of_nonneg_left (htop (incoming (x,w)))
    (h.nonneg _)).trans_eq (mul_comm _ _)

theorem Distribution.square (h : Distribution g x D B j ρ)
    (ha : 0 < a) (hR : 0 < R) (hρ : ρ ≤ a/R) :
    Expected volume (fun z => (average g x R a z)^2) (incidenceCost D B j * R * a^2) :=
  h.source.square (mul_pos (mul_pos h.cost_pos hR) (pow_pos ha _)) (h.section_bound ha hR hρ)

/-- The free parameter allows a prescribed fraction of the peak to be
absorbed, leaving a term proportional to the mass in a larger ball. -/
theorem Source.young (h : Source g x)
    (hp : Expected volume (fun z => (average g x R a z)^2) P)
    (hf : Expected volume f M) (hf' : Measurable f) (h₀ : ∀ z, 0 ≤ f z)
    (hF : ∀ z, f z ≤ F) (hs : 0 < s) :
    2*s * (∫ w, g w * (∫ z in strip (incoming (x,w):Velocity) R a, f z)) ≤
      M + s^2 * F * P := by
  have ht := (h₀ 0).trans (hF 0)
  have hq := hf.add (hp.scale (by positivity : 0 ≤ s^2 * F))
  have hi : Integrable (fun z => f z * average g x R a z) := by
    refine hf.integrable.mono' (hf'.mul (average_meas h.measurable _ _ _)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    have hv := h.mem R a z
    rw [Real.norm_of_nonneg (mul_nonneg (h₀ z) hv.1)]
    exact mul_le_of_le_one_right (h₀ z) hv.2
  rw [← (h.pair hf.integrable hf' R a).2,← integral_const_mul]
  refine (integral_mono (hi.const_mul _) hq.integrable ?_).trans hq.le
  intro z
  dsimp only
  linarith only [mul_nonneg (h₀ z) (sq_nonneg (1-s*average g x R a z)),
    mul_nonneg (sub_nonneg.mpr (hF z)) (sq_nonneg (s*average g x R a z))]

theorem Distribution.young (h : Distribution g x D B j ρ)
    (ha : 0 < a) (hR : 0 < R) (hρ : ρ ≤ a/R)
    (hf : Expected volume f M) (hf' : Measurable f) (h₀ : ∀ z, 0 ≤ f z)
    (hF : ∀ z, f z ≤ F) (hs : 0 < s) :
    2*s * (∫ w, g w * (∫ z in strip (incoming (x,w):Velocity) R a, f z)) ≤
      M + s^2 * F * (incidenceCost D B j * R * a^2) :=
  h.source.young (h.square ha hR hρ) hf hf' h₀ hF hs

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
