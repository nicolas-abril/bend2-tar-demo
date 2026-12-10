# nested match generator for Sigma packages (one level per match)
def destr(pk, fields, body, ind):
    out = []; cur = pk; n = len(fields)
    for i in range(n - 2):
        nxt = f"_r{i}"
        out.append(' ' * ind + f"match {cur}:")
        out.append(' ' * (ind + 2) + f"case ({fields[i]}, {nxt}):")
        ind += 4; cur = nxt
    out.append(' ' * ind + f"match {cur}:")
    out.append(' ' * (ind + 2) + f"case ({fields[n-2]}, {fields[n-1]}):")
    ind += 4
    for l in body:
        out.append(' ' * ind + l)
    return out
