import FengWangKac.BoltzmannApproxCapsCosts

/-! # One-sided drift with a common singularity exponent -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace ApproximationCaps
open CapMass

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
variable {b₁ b' : Angular} {β₁ : ℝ → ℝ} {ν₁ l₁ D₁ c₁ C₁ G₁ N₁ j₁ θ₁ : ℝ}
variable {π₁ : Powers κ ν₀ j} {π₂ : Powers κ ν₁ j}

theorem distant_contact (hi : Integrable (CapMass.test f x (a*ρ)) (full b γ').law)
    (hf : Density f) (hγ : VerySoft γ') (he : -(γ'+ν₀) ≤ κ) (hν : ν₀ < 1)
    (hκ : 0 < κ) (hj : κ < j)
    (ha : a ∈ Ioc (0:ℝ) 1) (hp : Placement ρ R K A L Y)
    (hs : CapMass.Scales f a κ j R) (hx : AtPeak f (a*ρ) x)
    (hF : LowerBall f c₀) (hc : 0 < c) (hC : 0 < C)
    (hfr : Frozen.Estimate b ν₀ c₀ 128 c C) (hw : Control f κ a P ε n)
    (hX : 1+‖x‖ ≤ Y) (hz : a^κ * ρ^j ≤ sample (CapMass.cap (a*ρ)) f x) :
    (a*ρ)^ν₀ * CapMass.drift b γ' f x (a*ρ) (localPairs x L (a*ρ))ᶜ +
      c/Y^3 * K^(-ν₀) * sample (CapMass.cap (a*ρ)) f x ≤
      (C*(A^5/L+A^(-ν₀))*CapMass.total (P+1) j κ + C*K^(-3-ν₀)*128*(R^j/ρ^j)) *
        sample (CapMass.cap (a*ρ)) f x := by
  let X := 1+‖x‖
  have hX' : 0 < X := by unfold X; positivity
  have hρ := hp.small.1
  have hr := mul_pos ha.1 hρ
  have hR := hρ.trans_le hp.previous.1
  have hK := zero_lt_one.trans_le hp.band
  have h₁ : 16*X*K ≤ A := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hX (by norm_num : (0:ℝ) ≤ 16)) hK.le).trans hp.angle
  have h₂ : 16*L*(a*ρ) ≤ 1 := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hp.unit ha.1.le).trans (by simpa using ha.2)
  have h₃ : a*R ≤ L*(a*ρ) := by
    rw [mul_left_comm L]
    exact mul_le_mul_of_nonneg_left hp.cover ha.1.le
  have ht := hs.potential hf hw hκ hj ha.1 ⟨hR,hp.previous.2⟩ h₃ x
  have h₄ : (∫ v in (closedBall x (L*(a*ρ)))ᶜ, ‖x-v‖^(γ'+ν₀)*f v) ≤ CapMass.total (P+1) j κ :=
    by
      have ht' := loosen hf ht (mul_pos (by linarith [hp.local_large]) hr) he
        (by linarith [hγ.2])
      rw [outer_eq rfl]
      exact ht'.le.trans_eq (by unfold CapMass.total; ring)

  have hZ := CapMass.cap_nonneg hf (a*ρ) x
  have hm := hfr hγ hf (CapMass.probe_cap hr) hx rfl hZ (show X = _ from rfl) hF
    (fun y _ hy => CapMass.cap_cover hf hr hy hx y) hp.band h₁ hp.gap h₂ h₄ hi
  have hh := (div_le_div_of_nonneg_left hc.le (pow_pos hX' 3)
    (pow_le_pow_left₀ hX'.le hX 3))
  rw [far_eq hi L]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ K^(-ν₀))) hZ)).trans (hm.trans ?_)
  rw [add_mul]
  apply add_le_add
  · exact le_of_eq (by ring)
  have hy : 32*X*K*ρ ≤ R := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hX (by norm_num : (0:ℝ) ≤ 32)) hK.le) hρ.le).trans hp.closer
  have hu := returned_mass hf ha.1 hρ hp.previous.1 (hs R ⟨le_rfl,hp.previous.2⟩) hy hz
  exact (mul_le_mul_of_nonneg_left hu (show 0 ≤ C*K^(-3-ν₀) by positivity)).trans_eq (by ring)

theorem combined (hi : Integrable (CapMass.test f x (a*ρ)) (full b γ').law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ₀ : VerySoft γ)
    (hγ : VerySoft γ') (hgg : γ ≤ γ') (he : -(γ'+ν₀) ≤ κ) (hν : ν₀ < 1)
    (hκ : 0 < κ) (hj : κ < j)
    (ha : a ∈ Ioc (0:ℝ) 1) (hp : Placement ρ R K A L Y)
    (hs : CapMass.Scales f a κ j R) (hx : AtPeak f (a*ρ) x)
    (hF : LowerBall f c₀) (hc : 0 < c) (hC : 0 < C)
    (hfr : Frozen.Estimate b ν₀ c₀ 128 c C) (hw : Control f κ a P ε n)
    (hX : 1+‖x‖ ≤ Y) (hz : a^κ * ρ^j ≤ sample (CapMass.cap (a*ρ)) f x) :
    (a*ρ)^ν₀ * CapMass.motion b γ' f x (a*ρ) + c/Y^3 * K^(-ν₀) * sample (CapMass.cap (a*ρ)) f x ≤
      CapMass.expense (nearCost γ G) C (CapMass.total (P+1) j κ) κ j ν₀ ρ R K A L * sample (CapMass.cap (a*ρ)) f x := by
  have hl := near_contact hi hf hb hγ₀ hγ hgg he ha hp (hs _ ⟨le_rfl,hp.previous.2⟩) hx
  have ht := distant_contact hi hf hγ he hν hκ hj ha hp hs hx hF hc hC hfr hw hX hz
  rw [split_motion hi L,CapMass.expense,mul_add,add_assoc,add_assoc
    (nearCost γ G * L^6 * (R^j/ρ^κ)),add_mul]
  exact add_le_add hl ht

theorem component (π₁ : Powers κ ν₀ j)
    (hi : Integrable (CapMass.test f x (a*ρ)) (full b γ').law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ₀ : VerySoft γ)
    (hγ : VerySoft γ') (hgg : γ ≤ γ') (he : -(γ'+ν₀) ≤ κ) (hν : ν₀ < 1)
    (hκ : 0 < κ) (hj : κ < j)
    (ha : a ∈ Ioc (0:ℝ) 1) (hp : Placement ρ (ρ^π₁.q) (ρ^(-π₁.k))
      (ρ^(-π₁.w)) (ρ^(-π₁.ℓ)) (ρ^(-π₁.η)))
    (hs : CapMass.Scales f a κ j (ρ^π₁.q)) (hx : AtPeak f (a*ρ) x)
    (hF : LowerBall f c₀) (hc : 0 < c) (hC : 0 < C)
    (hfr : Frozen.Estimate b ν₀ c₀ 128 c C) (hw : Control f κ a P ε n)
    (hε : ε ≤ 1) (hn : 0 < n) (hn' : j ≤ π₁.η*n)
    (hz : a^κ * ρ^j ≤ sample (CapMass.cap (a*ρ)) f x)
    (hsmall : loadAt π₁ (nearCost γ G) C (P+1) ρ ≤ c/2*ρ^π₁.d) :
    CapMass.motion b γ' f x (a*ρ) + CapMass.factor π₁ a c ρ * sample (CapMass.cap (a*ρ)) f x ≤ 0 := by
  have hX := hw.location hf ha.1 hp.small hε hn hn' hz
  have hh := (combined hi hf hb hγ₀ hγ hgg he hν hκ hj ha hp hs hx hF hc hC hfr hw hX hz).trans
    (mul_le_mul_of_nonneg_right hsmall (CapMass.cap_nonneg hf _ _))
  rw [π₁.damping hp.small.1] at hh
  have hρ := hp.small.1
  have ha' := ha.1
  apply le_of_mul_le_mul_left _ (show 0 < (a*ρ)^ν₀ by positivity)
  rw [mul_zero,mul_add,CapMass.factor,← mul_assoc _ _ (sample _ _ _),
    mul_div_cancel₀ _ (by positivity : (a*ρ)^ν₀ ≠ 0)]
  linarith only [hh]

end ApproximationCaps
end FengWangKac.Boltzmann.Continuation.Viscosity
