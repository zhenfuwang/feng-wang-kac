import FengWangKac.BoltzmannCapMassSchedule

/-! # One step in the iteration of subcritical mass bounds -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}

variable {π₁ : Powers κ ν₀ j}

theorem stage (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hG : Charges b ν₀ G) (hν : ν₀ < 1) (he : κ = -(γ+ν₀)) (hκ : 0 < κ)
    (hj : κ < j) (hF : ∀ t ≥ 0, LowerBall (u t) c₀)
    (hc : 0 < c) (hC : 0 < C) (hfr : Frozen.Estimate b ν₀ c₀ 128 c C)
    (ha : a ∈ Ioc (0:ℝ) 1) (hε : ε ≤ 1) (hn : 0 < n) (hn' : j ≤ π₁.η*n)
    (hδ : 0 < δ) (hT : 0 ≤ T-δ*a^ν₀) (hw : Window u T κ ν₀ a P δ ε n)
    (hr : Ready π₁ (nearCost γ G) C P c δ ρ)
    (ht : t ∈ Icc (start T δ a ν₀ ρ) T)
    (hs : ∀ z ∈ Icc (start T δ a ν₀ (ρ^π₁.q)) t, Scales (u z) a κ j (ρ^π₁.q)) :
    Scale (u t) a κ j ρ := by
  let R := ρ^π₁.q
  let s := start T δ a ν₀ R
  have hρ := hr.1.small
  have ha' := ha.1
  have hρ' := hρ.1
  have hR : R ∈ Ioc (0:ℝ) 1 := ⟨hρ.1.trans_le hr.1.previous.1,hr.1.previous.2⟩
  have h₀ : T-δ*a^ν₀ ≤ s := (start_bounds hδ ha.1 hb.exponent.1 T hR).1
  have hst : s ≤ t := by
    refine le_trans ?_ ht.1
    have hd := Real.rpow_le_rpow hρ.1.le hr.1.previous.1 hb.exponent.1.le
    unfold s start R
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ δ*a^ν₀ by positivity)]
  have h₁ := hT.trans h₀
  have h₂ : Icc s t ⊆ Ici 0 := fun z h => h₁.trans h.1
  have h₃ : Ioc s t ⊆ Ioi 0 := fun z h => h₁.trans_lt h.1
  have hp := mul_pos ha.1 hρ.1
  have hu := mul_le_one₀ ha.2 hρ.1.le hρ.2
  have hstart : path u (a*ρ) s ≤ a^κ := by
    have hw' := hw s ⟨h₀,hst.trans ht.2⟩
    have hh := hw'.base (hl.density _ h₁) ha.1 hρ (hε.trans_eq (Real.rpow_zero ρ).symm)
    rwa [Scale,Real.rpow_zero,mul_one] at hh
  refine wait_bound (Y := path u (a*ρ)) (s := s) (t := t) hst ((path_lip hl hp hu).mono h₂)
    (fun z h => (abs_of_nonneg (path_nonneg hl hp hu (h₂ h))).trans_le (path_le hl hp hu (h₂ h)))
    (π₁.factor_pos ha.1 hc hρ.1).le (by positivity : 0 ≤ a^κ*ρ^j) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono h₃ le_rfl) (path_ae hl hb hν hp hu)] with z hz hg
    obtain ⟨x,hx,hx'⟩ := hg
    have hz' := h₁.trans hz.1.le
    rw [hx',path,hx.eq]
    exact fun hh => π₁.drift (test_int hl hb hν hz' hp x) (hl.density z hz') hG
      S.soft he hκ hj ha hr.1 (hs _ ⟨hz.1.le,hz.2⟩) hx (hF _ hz') hc hC hfr
      (hw z ⟨h₀.trans hz.1.le,hz.2.trans ht.2⟩) hε hn hn' hh hr.2.1
  · rw [mul_comm (a^κ)]
    exact mul_le_mul (hr.attenuation hc ha.1 hδ ht.1) hstart
      (path_nonneg hl hp hu h₁) (by positivity)

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
