import FengWangKac.BoltzmannFarDecayCarry

/-! # Induction on radii from one large-scale growth bound -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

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
namespace FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}

def entryOrder (w₀ : Tuning κ ν₀) := w₀.s+6*w₀.p*κ

theorem Tuning.entry_lt (w₀ : Tuning κ ν₀) (hk : 0 < κ) : w₀.s < entryOrder w₀ := by
  have h := zero_lt_one.trans (w₀.radius_pos.trans (w₀.far.trans w₀.split))
  exact lt_add_of_pos_right _ (by positivity)

theorem descent_coercive (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hk : 2 ≤ κ) (he : -(γ+ν₀) ≤ κ) (hα : 6*α = ν₀)
    (hc : 0 < c₀) (hs : Slope w₀.n C) (h₀ : Tilt w₀.n H) (hB : 1 ≤ B)
    (hU : 2 ≤ U) (hslow : ∀ ⦃y z : Velocity⦄, ‖z-y‖ ≤ 1 →
      (LogMorrey.size U z)^(-w₀.s) ≤ 2*(LogMorrey.size U y)^(-w₀.s))
    (hchoice : ∀ Y ≥ U, ∀ ⦃r a : ℝ⦄, 0 < r → a ≤ 1 → Y^(6*w₀.p)*r ≤ a →
      ∃ R K J L Q Z₁ : ℝ, R*r ≤ a ∧
        Gear w₀.n κ ν₀ α (CapMass.nearCost γ G) H C G c₀ B Y
          (rate c₀ (l/2) ν₀ Y) (Y^(-w₀.s)) R K J L Q Z₁ r ∧
        ∀ t ∈ Icc (0:ℝ) T, Coercive b γ ν₀ G l c₀ (u t) K L r κ B w₀.n)
    (ha : a ∈ Ioc (0:ℝ) (1/5))
    (hG : ∀ t ∈ Icc (0:ℝ) T, CapMass.Growth (u t) a B κ)
    (hn : entryOrder w₀ ≤ n₁)
    (hi : ∀ r ∈ Ioc (0:ℝ) a, Light f r κ (U^(-w₀.s)/2) n₁)
    (hh : ∀ t ∈ Icc (0:ℝ) T, Light (u t) a κ (U^(-entryOrder w₀)) n₁) :
    ∀ r ∈ Ioc (0:ℝ) a, ∀ t ∈ Icc (0:ℝ) T, ∀ y,
      sample (CapMass.cap r) (u t) y ≤ (LogMorrey.size U y)^(-w₀.s)*r^κ := by
  have hf : Density f := by rw [← hl.initial]; exact hl.density _ le_rfl
  have hu : 1 ≤ U := by linarith
  have hk' : 0 < κ := by linarith
  have hs' := w₀.weight
  have hp := w₀.entry_lt hk'
  refine descend a ?_
  intro r hr ih t ht y
  let Y := LogMorrey.size U y
  have hY := hu.trans (size_ge U y)
  have hY' := zero_lt_one.trans_le hY
  rcases le_total a (Y^(6*w₀.p)*r) with h|h
  · have hd := hl.density _ ht.1
    have hp' : 1 < w₀.p := w₀.radius_pos.trans (w₀.far.trans w₀.split)
    have hy : 2 ≤ Y^(6*w₀.p) :=
      hU.trans ((size_ge U y).trans ((Real.rpow_one Y).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le hY (by linarith))))
    refine larger hd hk' hr hu (le_refl 1) hy ?_
      (LogMorrey.entry hu (hs'.trans hp) hn (hh t ht) hd y) (by simpa only [one_mul] using h)
    rw [one_mul,← Real.rpow_mul hY'.le,← Real.rpow_add hY']
    exact le_of_eq (congrArg (fun p : ℝ => Y^p) (by unfold entryOrder; ring))
  obtain ⟨R,K,J,L,Q,Z₁,hrr,hw,hF⟩ :=
    hchoice _ (size_ge U y) hr.1 (ha.2.trans (by norm_num)) h
  have hcoarse : R*r ∈ Icc (2*r) a :=
    ⟨mul_le_mul_of_nonneg_right hw.strict hr.1.le,hrr⟩
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  refine carry hl hb hg hν hk he hc hs h₀ w₀.index hw hr.1 hB hα
    (by unfold LogMorrey.size; linarith) (fun _ ht' => hF _ (hsub ht')) ?_ ?_ ?_ ht.1
  · intro z hz s hpos hlow hhigh
    rcases le_total a s with has|has
    · exact hG z (hsub hz) s hpos has hhigh
    apply CapMass.peak_le
    intro v
    have hm := Real.rpow_le_one_of_one_le_of_nonpos (hu.trans (size_ge U v))
      (neg_nonpos.mpr hs'.le)
    exact (ih s ⟨hlow,has⟩ z (hsub hz) v).trans
      (mul_le_mul_of_nonneg_right (hm.trans hB) (by positivity))
  · intro z hz v hv
    have he' : ‖v-y‖ ≤ 1 := by linarith only [hv,hw.short]
    refine (ih _ hcoarse z (hsub hz) v).trans (mul_le_mul_of_nonneg_right (hslow he') ?_)
    exact Real.rpow_nonneg (mul_nonneg (zero_le_one.trans hw.geometry.radius) hr.1.le) _
  intro z hz
  exact initial hf hu hs' (hp.le.trans hn) (hi r hr) (hslow (hz.trans (hw.control hr.1).2)) hr.1

theorem descent_of_damping (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (hα : 6*α = ν₀)
    (hc : 0 < c₀) (hs : Slope w₀.n C) (h₀ : Tilt w₀.n H) (hB : 1 ≤ B)
    (hU : 2 ≤ U) (hslow : ∀ ⦃y z : Velocity⦄, ‖z-y‖ ≤ 1 →
      (LogMorrey.size U z)^(-w₀.s) ≤ 2*(LogMorrey.size U y)^(-w₀.s))
    (hchoice : ∀ Y ≥ U, ∀ ⦃r a : ℝ⦄, 0 < r → a ≤ 1 → Y^(6*w₀.p)*r ≤ a →
      ∃ R K J L Q Z₁ : ℝ, R*r ≤ a ∧
        Gear w₀.n κ ν₀ α (CapMass.nearCost γ G) H C G c₀ B Y
          (rate c₀ (l/2) ν₀ Y) (Y^(-w₀.s)) R K J L Q Z₁ r ∧
        ∀ t ∈ Icc (0:ℝ) T, Damping b γ ν₀ G l c₀ (u t) K L r)
    (ha : a ∈ Ioc (0:ℝ) (1/5))
    (hG : ∀ t ∈ Icc (0:ℝ) T, CapMass.Growth (u t) a B κ)
    (hn : entryOrder w₀ ≤ n₁)
    (hi : ∀ r ∈ Ioc (0:ℝ) a, Light f r κ (U^(-w₀.s)/2) n₁)
    (hh : ∀ t ∈ Icc (0:ℝ) T, Light (u t) a κ (U^(-entryOrder w₀)) n₁) :
    ∀ r ∈ Ioc (0:ℝ) a, ∀ t ∈ Icc (0:ℝ) T, ∀ y,
      sample (CapMass.cap r) (u t) y ≤ (LogMorrey.size U y)^(-w₀.s)*r^κ := by
  refine descent_coercive hl hb hg hν hk he.ge hα hc hs h₀ hB hU hslow ?_ ha hG hn hi hh
  intro Y hY r a hr ha hscale
  obtain ⟨R,K,J,L,Q,Z₁,hrr,hw,hF⟩ := hchoice Y hY hr ha hscale
  exact ⟨R,K,J,L,Q,Z₁,hrr,hw,fun t ht => (hF t ht).coercive he B w₀.n⟩

theorem descent (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (hα : 6*α = ν₀)
    (hc : 0 < c₀) (hs : Slope w₀.n C) (h₀ : Tilt w₀.n H) (hB : 1 ≤ B)
    (hU : 2 ≤ U) (hslow : ∀ ⦃y z : Velocity⦄, ‖z-y‖ ≤ 1 →
      (LogMorrey.size U z)^(-w₀.s) ≤ 2*(LogMorrey.size U y)^(-w₀.s))
    (hchoice : ∀ Y ≥ U, ∀ ⦃r a : ℝ⦄, 0 < r → a ≤ 1 → Y^(6*w₀.p)*r ≤ a →
      ∃ R K J L Q Z₁ : ℝ, R*r ≤ a ∧
        Gear w₀.n κ ν₀ α (CapMass.nearCost γ G) H C G c₀ B Y
          (rate c₀ (l/2) ν₀ Y) (Y^(-w₀.s)) R K J L Q Z₁ r)
    (ha : a ∈ Ioc (0:ℝ) (1/5)) (hF : ∀ t ∈ Icc (0:ℝ) T, Reservoir (u t) c₀)
    (hG : ∀ t ∈ Icc (0:ℝ) T, CapMass.Growth (u t) a B κ)
    (hn : entryOrder w₀ ≤ n₁)
    (hi : ∀ r ∈ Ioc (0:ℝ) a, Light f r κ (U^(-w₀.s)/2) n₁)
    (hh : ∀ t ∈ Icc (0:ℝ) T, Light (u t) a κ (U^(-entryOrder w₀)) n₁) :
    ∀ r ∈ Ioc (0:ℝ) a, ∀ t ∈ Icc (0:ℝ) T, ∀ y,
      sample (CapMass.cap r) (u t) y ≤ (LogMorrey.size U y)^(-w₀.s)*r^κ := by
  refine descent_of_damping hl hb hg hν hk he hα hc hs h₀ hB hU hslow ?_ ha hG hn hi hh
  intro Y hY r a hr ha hscale
  obtain ⟨R,K,J,L,Q,Z₁,hrr,hw⟩ := hchoice Y hY hr ha hscale
  exact ⟨R,K,J,L,Q,Z₁,hrr,hw,fun t ht => reservoir_damping hb hg hν hc (hF t ht) K L r⟩

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
