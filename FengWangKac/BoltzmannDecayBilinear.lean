import FengWangKac.BoltzmannDecayTranslate

/-! # A bilinear difference identity through both noncutoff integrations -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


namespace Decay
open Sums
open scoped ContDiff
variable {b : Angular} {β : ℝ → ℝ} {γ C D A B K L M R r t s a c T θ l ν : ℝ}
variable {i j k m n : ℕ} {f g h u₀ : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {v w x y z δ η ξ ζ : Velocity} {p q : Pair} {σ : Direction} {W : Rate}
variable {F G H : Pair → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {f₁ f₂ g₁ g₂ : Velocity → ℝ} {L₁ L₂ M₁ M₂ : ℝ}

theorem flux_sub (W : Rate) (f₁ f₂ g₁ g₂ : Velocity → ℝ) (p : Pair) (σ : Direction) :
    flux W f₁ g₁ p σ - flux W f₂ g₂ p σ =
      flux W (f₁-f₂) g₁ p σ + flux W f₂ (g₁-g₂) p σ := by
  simp only [flux,mirrorSum,product,Pi.sub_apply]
  ring

theorem paired_sub (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z)
    (hf : Second (2*k) f₁ L₁) (hf' : Second (2*k) f₂ L₂)
    (hg : Second (2*k) g₁ M₁) (hg' : Second (2*k) g₂ M₂)
    (hu : Second (2*k) (f₁-f₂) A) (hv : Second (2*k) (g₁-g₂) B) (p : Pair) :
    paired W f₁ g₁ p - paired W f₂ g₂ p =
      paired W (f₁-f₂) g₁ p + paired W f₂ (g₁-g₂) p := by
  rw [paired,paired,paired,paired,← mul_sub,← mul_add,
    ← integral_sub (hf.flux_int hg hb hw p) (hf'.flux_int hg' hb hw p),
    ← integral_add (hu.flux_int hg hb hw p) (hf'.flux_int hv hb hw p)]
  simp_rw [flux_sub]

theorem collision_sub (hb : b.Folded) (hγ : VerySoft γ) (hw : ∀ z, W z ≤ full b γ z)
    (hk : 4 ≤ k) (hf : Second (2*k) f₁ L₁) (hf' : Second (2*k) f₂ L₂)
    (hg : Second (2*k) g₁ M₁) (hg' : Second (2*k) g₂ M₂)
    (hu : Second (2*k) (f₁-f₂) A) (hv : Second (2*k) (g₁-g₂) B) (v : Velocity) :
    collision W f₁ g₁ v - collision W f₂ g₂ v =
      collision W (f₁-f₂) g₁ v + collision W f₂ (g₁-g₂) v := by
  rw [collision,collision,collision,collision,
    ← integral_sub (hf.paired_int hg hb hγ hw hk v) (hf'.paired_int hg' hb hγ hw hk v),
    ← integral_add (hu.paired_int hg hb hγ hw hk v) (hf'.paired_int hv hb hγ hw hk v)]
  exact integral_congr_ae (ae_of_all _ fun w => paired_sub hb hw hf hf' hg hg' hu hv (v,w))

theorem collision_gap (hb : b.Folded) (hγ : VerySoft γ) (hw : ∀ z, W z ≤ full b γ z)
    (hk : 4 ≤ k) (hf : Second (2*k) f L) (hg : Second (2*k) g L)
    (hd : Second (2*k) (f-g) D) (v : Velocity) :
    |collision W f f v - collision W g g v| ≤ 2 * L * D * price k b γ * tail k v := by
  rw [collision_sub hb hγ hw hk hf hg hf hg hd hd]
  exact (abs_sum (hd.collision_bound hf hb hγ hw hk v)
    (hg.collision_bound hd hb hγ hw hk v)).trans_eq (by ring)

end Decay

end FengWangKac.Boltzmann
