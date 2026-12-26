import FengWangKac.ShortTailMarginal

/-!
# Joint law of two distinct particles on the high branch

Two insertions, in the correct order, isolate the chosen coordinates and
leave a probability product in the remaining coordinates. The result also
applies to the high branch after multiplying by the spare energy weight.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.ShortTail

variable {N : ℕ} {L : ℝ} {G : Configuration N → ℝ}

private theorem split_pair (n : ℕ) (i : Fin (n+2)) (k : Fin (n+1)) :
    ∃ e : (Velocity × Velocity) × Configuration n ≃ᵐ Configuration (n+2),
      MeasurePreserving e ∧ ∀ p, e p = insertVelocity i p.1.1 (insertVelocity k p.1.2 p.2) := by
  let e₁ : Velocity × Configuration (n+1) ≃ᵐ Configuration (n+2) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => Velocity) i).symm
  let e₂ : Velocity × Configuration n ≃ᵐ Configuration (n+1) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => Velocity) k).symm
  have h₁ : MeasurePreserving e₁ := (volume_preserving_piFinSuccAbove (fun _ => Velocity) i).symm
  have h₂ : MeasurePreserving e₂ := (volume_preserving_piFinSuccAbove (fun _ => Velocity) k).symm
  let e₃ := (MeasurableEquiv.refl Velocity).prodCongr e₂
  have h₃ : MeasurePreserving e₃ :=
    (MeasurePreserving.id (volume : Measure Velocity)).prod h₂
  exact ⟨(MeasurableEquiv.prodAssoc.trans e₃).trans e₁,
    (volume_preserving_prodAssoc.trans h₃).trans h₁,fun p => rfl⟩

theorem marginal_pair_of_product (hL : 0 < L) (hi : Integrable G)
    (hn : ∀ᵐ V ∂volume, 0 ≤ G V)
    (hb : ∀ᵐ V ∂volume, G V ≤ exp (-2 * (N:ℝ)) * tensorDensity (reference L) V)
    (i j : Fin N) (hij : i ≠ j) :
    ∃ g : Velocity × Velocity → ℝ, Marginal G (fun V => (V i,V j)) g ∧
      ∀ᵐ x ∂volume, g x ≤ exp (-2 * (N:ℝ)) * (reference L x.1 * reference L x.2) := by
  match N with
  | 0 => exact Fin.elim0 i
  | 1 => exact (hij (Subsingleton.elim _ _)).elim
  | n+2 =>
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
    obtain ⟨e,he,he'⟩ := split_pair n i k
    refine marginal_of_split hL hi hn (fun V => (V i,V (i.succAbove k)))
      (fun x => exp (-2 * ((n+2:ℕ):ℝ)) * (reference L x.1 * reference L x.2)) e he ?_ ?_
    · intro p
      simp only [he',insertVelocity_same,insertVelocity_other]
    · filter_upwards [he.quasiMeasurePreserving.ae hb] with p hp
      refine hp.trans_eq ?_
      rw [he',tensorDensity_insertVelocity,tensorDensity_insertVelocity]
      ring

theorem Dominated.marginal_pair (h : Dominated L G) (hL : 0 < L)
    (hi : Integrable G) (i j : Fin N) (hij : i ≠ j) :
    ∃ g : Velocity × Velocity → ℝ, Marginal G (fun V => (V i,V j)) g ∧
      ∀ᵐ x ∂volume, g x ≤ exp (-2 * (N:ℝ)) * (reference L x.1 * reference L x.2) :=
  marginal_pair_of_product hL hi (h.mono fun _ hv => hv.1) (h.plain hL) i j hij

theorem Dominated.marginal_weighted_pair (h : Dominated L G) (hL : 0 < L)
    (hi : Integrable G) (i j : Fin N) (hij : i ≠ j) :
    ∃ g : Velocity × Velocity → ℝ,
      Marginal (fun V => exp (energyTilt L * energy V) * G V) (fun V => (V i,V j)) g ∧
      ∀ᵐ x ∂volume, g x ≤ exp (-2 * (N:ℝ)) * (reference L x.1 * reference L x.2) :=
  marginal_pair_of_product hL (h.weighted hL hi).1
    (h.mono fun _ hv => mul_nonneg (exp_pos _).le hv.1) (h.mono fun _ hv => hv.2) i j hij

end FengWangKac.ShortTail
