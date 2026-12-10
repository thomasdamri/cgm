import json


def add_cgm_fills(doc, fills_path, layer="CGM_FILLS"):
    """Add the CGM's solid fills to the DXF as HATCH entities drawn underneath everything else."""
    msp = doc.modelspace()
    if layer not in doc.layers:
        doc.layers.add(layer)
    hatches = []
    for fill in json.load(open(fills_path)):
        hatch = msp.add_hatch(dxfattribs={"layer": layer})
        hatch.rgb = tuple(int(fill["colour"][i : i + 2], 16) for i in (1, 3, 5))
        for ring in fill["rings"]:
            hatch.paths.add_polyline_path(ring, is_closed=True)
        hatches.append(hatch.dxf.handle)
    # Redraw order: fills first, then every other entity in its existing order.
    n = len(hatches)
    order = {e.dxf.handle: f"{int(e.dxf.handle, 16) + n + 1:X}" for e in msp}
    order.update({h: f"{i + 1:X}" for i, h in enumerate(hatches)})
    msp.set_redraw_order(order)
